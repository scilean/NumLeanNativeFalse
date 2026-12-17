import NumLeanNativeFalse.All
import NumLeanNativeFalse.Report
import Misconfigured.Tests

/-!
# The runner: `lake exe nativefalse`

Every test runs in a process of its own with a time limit: a test may hang, or die of what it provokes (a read
outside a buffer), and the others must still report. The parent prints the outcomes grouped by target and by the
theorem a difference refutes, and writes a result file.

```
lake exe nativefalse                 all tests, results/<cpu-c-library-device>.json
  --list                              the tests, not run
  --inventory                         inventory.json: every trusted declaration of the libraries, and its tests
  --only <text>                       the tests whose name contains <text>
  --part <i>/<n>                      every n-th of these tests, from the i-th (1 to n): a long run in n parts
  --update                            keep the outcomes of the other tests that the result file has
  --timeout <seconds>                 per test (default 300)
  --out <file>                        the result file ("-": none)
```
-/

open NumLeanNativeFalse Lean

structure Config where
  list : Bool := false
  inventory : Bool := false
  only : Option String := none
  timeout : Nat := 300
  part : Nat × Nat := (1, 1)
  update : Bool := false
  out : Option String := none
  child : Option String := none

def parse : Config → List String → Except String Config
  | c, [] => pure c
  | c, "--list" :: r => parse { c with list := true } r
  | c, "--inventory" :: r => parse { c with inventory := true } r
  | c, "--only" :: s :: r => parse { c with only := some s } r
  | c, "--part" :: s :: r => match (s.splitOn "/").map String.toNat? with
    | [some i, some n] => if 1 ≤ i ∧ i ≤ n then parse { c with part := (i, n) } r else throw s!"no part {s}"
    | _ => throw s!"no part {s}"
  | c, "--update" :: r => parse { c with update := true } r
  | c, "--timeout" :: s :: r => parse { c with timeout := s.toNat! } r
  | c, "--out" :: s :: r => parse { c with out := some s } r
  | c, "--child" :: s :: r => parse { c with child := some s } r
  | _, a :: _ => throw s!"unknown argument {a}"

def marker : String := outcomeMarker

/-- The child: one test, its outcome as one marked line. A test that needs an OpenCL device is skipped without one. -/
def runChild (t : Test) : IO UInt32 := do
  let o ← if t.onDevice && !(← Report.hasDevice) then pure (Outcome.skipped "no OpenCL device")
    else try t.run () catch e => pure (Outcome.error (toString e))
  IO.println (marker ++ (o.toJson).compress)
  (← IO.getStdout).flush
  return 0

/-- One test in a process of its own. -/
def runIsolated (c : Config) (t : Test) (env : Array (String × Option String) := #[]) : IO Outcome := do
  let cache ← do
    match ← IO.getEnv "HOME" with
    | none => pure none
    | some h =>
      let d := (h : System.FilePath) / ".cache" / "nativefalse"
      IO.FS.createDirAll d
      -- NumLean uses a cache that only the user can write
      IO.setAccessRights d { user := { read := true, write := true, execution := true } }
      pure (some d.toString)
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString
    args := #["--child", t.name]
    -- a launch that the test of the launch sends to the semantics stops a program otherwise (`runSemantics`)
    -- and the kernels that the JIT compiles are kept apart from those of the user's programs
    env := #[("NUMLEAN_ALLOW_SEMANTICS", some "1")] ++ (cache.map fun d => ("XDG_CACHE_HOME", some d)).toArray ++ env
    stdout := .piped, stderr := .piped, stdin := .null }
  let out ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let err ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  let mut waited := 0
  let mut code : Option UInt32 := none
  while code.isNone && waited < c.timeout * 20 do
    code ← child.tryWait
    if code.isNone then
      IO.sleep 50
      waited := waited + 1
  match code with
  | none =>
    child.kill
    discard <| child.wait
    return .timeout c.timeout
  | some exit =>
    let text := match out.get with | .ok s => s | .error _ => ""
    let errText := match err.get with | .ok s => s | .error _ => ""
    -- what the run-time code said on `stderr` (a refused launch says so there and goes on)
    let said := (errText.splitOn "\n").filter fun l => l.startsWith "NumLean" || l.startsWith "PANIC" ||
      l.startsWith "INTERNAL PANIC" || l.startsWith "numleanopencl"
    let note := if said.isEmpty then "" else s!" [stderr: {said.eraseDups.take 2}]"
    match (text.splitOn "\n").find? (·.startsWith marker) with
    | some l =>
      match (Json.parse (l.drop marker.length).toString).toOption.bind Outcome.ofJson? with
      | some (.refuted w) => return .refuted (w ++ note)
      | some o => return o
      | none => return .error s!"unreadable outcome: {l}"
    | none =>
      -- what the process said last, so that a crash can be told from a process that never started
      let last := ((errText.splitOn "\n").filter (!·.trimAscii.isEmpty)).getLast?.getD ""
      return .crashed s!"exit code {exit}, no outcome{note}{if last.isEmpty then "" else s!"; last line of stderr: {last.take 300}"}"

def pad (s : String) (n : Nat) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')

def main (args : List String) : IO UInt32 := do
  let c ← match parse {} args with
    | .ok c => pure c
    | .error e => IO.eprintln e; return 2
  let tests := NumLeanNativeFalse.all ++ Misconfigured.tests
  if let some name := c.child then
    match (tests ++ NumLeanNativeFalse.hidden ++ NumLeanNativeFalse.deviceHidden).find? (·.name == name) with
    | some t => return ← runChild t
    | none => IO.eprintln s!"no test {name}"; return 2
  let tests := match c.only with
    | some s => tests.filter fun (t : Test) => (t.name.splitOn s).length > 1
    | none => tests
  let tests := (tests.zipIdx.filter fun (_, i) => i % c.part.2 + 1 == c.part.1).map (·.1)
  if c.inventory then
    -- the trusted declarations of the libraries, and how many tests target each: `inventory.json`
    let all := NumLeanNativeFalse.all ++ Misconfigured.tests
    let j := Json.arr (NumLeanNativeFalse.inventory.map fun (n, kind, mod) => Json.mkObj [
      ("name", toString n), ("kind", kind), ("module", toString mod),
      -- the tests that go in through it, and the gaps that only name it among what they are about
      ("tests", (all.filter fun (t : Test) => t.target.name == n).length),
      ("gaps", Json.arr (((all.map (·.gap)).filter fun g => g.decls.any (·.name == n)).map (·.id) |>.eraseDups.toArray.map Json.str))])
    IO.FS.writeFile "inventory.json" (j.pretty ++ "\n")
    let targets := NumLeanNativeFalse.inventory.filter fun (n, _, _) => all.any fun (t : Test) => t.target.name == n
    let named := NumLeanNativeFalse.inventory.filter fun (n, _, _) => !targets.any (·.1 == n) &&
      all.any fun (t : Test) => t.gap.decls.any (·.name == n)
    IO.println s!"{NumLeanNativeFalse.inventory.size} trusted declarations, {targets.size} the target of a test, {named.size} only named by a gap: inventory.json"
    return 0
  if c.list then
    for t in tests do
      IO.println s!"{pad t.name 44} L{t.layer.num}  {pad t.loc 40} target {t.target.name}  breaks {t.breaks.map toString |>.getD "-"}  [{t.gap.id}]"
    return 0
  let envJ ← Report.environment
  let machine ← Report.machineLine
  IO.println s!"machine: {machine}"
  IO.println (← if ← Report.hasDevice then Report.deviceInfo else pure "no OpenCL device")
  IO.println "\n\"native ⊢ False\": compiled code contradicts a theorem of the library, with nothing assumed, so a proof by\nnative_decide over it can prove False (certified: a module of Certified/ does). \"differs\": the compiled code\ndisagrees with its specification where nobody promised agreement, or under an assumption the test does not prove.\nLean's kernel and proofs that do not trust compiled code are not affected."
  let mut results : Array (Test × Outcome) := #[]
  let mut lastGroup := ""
  -- asked once: every question to Lake takes seconds
  let mut asked : Array (String × Option String) := #[]
  for (pre, program) in Misconfigured.programs do
    if tests.any (·.name.startsWith pre) then
      asked := asked.push (askedVar program, some (match ← programUpToDate program with | some b => toString b | none => "unknown"))
  for t in tests do
    let group := s!"target {t.target.name}, refutes {t.breaks.map toString |>.getD "(nothing: not a theorem)"}"
    if group != lastGroup then
      IO.println s!"\n{group}"
      lastGroup := group
    let o ← runIsolated c t asked
    let detail := (o.detail.splitOn "\n").headD ""
    let label := if o matches .refuted _ then refutedLabel t.layer t.assumes else o.tag
    let cert := match t.certified, o with
      | some m, .refuted _ => s!"  [certified: {m}]"
      | _, _ => ""
    IO.println s!"  {pad label 14} L{t.layer.num} {pad t.name 44} {detail.take 230}{if t.assumes.isSome && o matches .refuted _ then "  (assumes: " ++ t.assumes.get! ++ ")" else ""}{cert}"
    (← IO.getStdout).flush
    results := results.push (t, o)
  -- the summary, by layer
  IO.println ""
  for l in [Layer.plumbing, .exactCore, .claimed, .lawful, .unspecified] do
    let rs := results.filter (·.1.layer == l)
    unless rs.isEmpty do
      let count (p : Outcome → Bool) := (rs.filter fun r => p r.2).size
      IO.println s!"layer {l.num} ({l.name}): {count (· matches .holds _)} hold, {(rs.filter fun r => r.2 matches .refuted _ && refutedLabel l r.1.assumes == "native ⊢ False").size} native ⊢ False, {(rs.filter fun r => r.2 matches .refuted _ && refutedLabel l r.1.assumes != "native ⊢ False").size} differ, \
        {count (· matches .timeout _)} timed out, {count (· matches .crashed _)} crashed, \
        {count (fun o => o matches .skipped _ || o matches .error _)} skipped or in error"
  let file := match c.out with
    | some f => f
    | none => s!"results/{Report.slug machine}.json"
  unless file == "-" do
    let shown := NumLeanNativeFalse.all ++ Misconfigured.tests
    let run := results.map fun (t, o) => (t.name, Json.mkObj [
        ("name", t.name), ("source", t.loc), ("target", toString t.target.name), ("target_kind", t.target.kind),
        ("target_module", toString t.target.module), ("target_line", t.target.line),
        ("runtime_body", t.target.impl.map toString |>.getD ""), ("runtime_body_module", toString t.target.implModule),
        ("runtime_body_line", t.target.implLine), ("gap", t.gap.id),
        ("breaks", t.breaks.map toString |>.getD ""),
        ("layer", t.layer.num), ("layer_name", t.layer.name), ("doc", t.doc),
        ("assumes", t.assumes.getD ""), ("certified", t.certified.getD ""), ("outcome", o.tag.toLower),
        ("label", if o matches .refuted _ then refutedLabel t.layer t.assumes else o.tag.toLower),
        ("detail", o.detail)])
    -- the outcomes that the file has of tests that did not run now; only of the same machine and the same libraries
    let mut old : Array (String × Json) := #[]
    let mut runs : Array Json := #[]
    if c.update && (← System.FilePath.pathExists file) then
      match Json.parse (← IO.FS.readFile file) with
      | .error e => IO.eprintln s!"{file}: {e}"; return 2
      | .ok j =>
        let same (e : Json) : String := (e.setObjVal! "date" .null).compress
        unless same (j.getObjValD "environment") == same envJ do
          IO.eprintln s!"{file} is of another environment: not updated"; return 2
        runs := (j.getObjValD "runs").getArr?.toOption.getD #[]
        for t in (j.getObjValD "tests").getArr?.toOption.getD #[] do
          old := old.push ((t.getObjValAs? String "name").toOption.getD "", t)
    let entries := shown.toArray.filterMap fun t =>
      ((run.find? (·.1 == t.name)).orElse fun _ => old.find? (·.1 == t.name)).map fun (_, j) => (t, j)
    let j := Json.mkObj [
      ("format", 6),
      -- one entry per call of the runner that this file holds outcomes of
      ("runs", Json.arr (runs.push (Json.mkObj [("date", envJ.getObjValD "date"), ("only", c.only.getD ""),
        ("part", s!"{c.part.1}/{c.part.2}"), ("timeout", c.timeout), ("tests", results.size)]))),
      ("environment", envJ),
      ("gaps", Json.arr ((entries.toList.map (·.1.gap)).foldl (fun (acc : List Gap) g => if acc.any (·.id == g.id) then acc else acc ++ [g]) [] |>.toArray.map fun g =>
        Json.mkObj [("id", g.id), ("claim", g.claim), ("kind", g.kind), ("doc", g.doc), ("status", g.status),
          ("declarations", Json.arr (g.decls.toArray.map fun d => Json.mkObj [
            ("name", toString d.name), ("trusted", d.kind), ("module", toString d.module), ("line", d.line),
            ("runtime_body", d.impl.map toString |>.getD ""), ("runtime_body_module", toString d.implModule),
            ("runtime_body_line", d.implLine)]))])),
      ("tests", Json.arr (entries.map (·.2)))]
    if let some dir := (System.FilePath.mk file).parent then IO.FS.createDirAll dir
    IO.FS.writeFile file (j.pretty ++ "\n")
    IO.println s!"\nwritten: {file}"
  return 0
