/-
`skycheck`: runs the verified per-structure checker over a certificate file.

usage: skycheck <n> <library> <certfile> <cadical> <workdir>

Certificate blocks (written by `stage2` with CERTIFY=<file>):
  S <b> x,y,z ...      structure (its bases)
  T <hex>              exact transversal (bit i = vertex i)       -> Item.trans
  O <i> f0 f1 ...      copy of library graph i along f            -> Item.obs
  Q a u c w            4-cycle a-u-c-w-a                          -> Item.cyc
  R a c u              triangle a-c-u                             -> Item.tri
  E | U                end of block (U = unresolved: fails)

For every block the checker adds its own items (all non-base triangles, 4-cycles through base edges,
degree clauses), writes the CNF, runs CaDiCaL for an LRAT proof (untrusted), and accepts only if
`SkyLadder.check` returns true. `SkyLadder.check_sound` turns acceptance into the theorem that no
reduced, obstruction-free graph has these bases as its triangles.
-/
import SkyLadder.Encode
import SkyLadder.EnumDefs
import SkyLadder.ObsDefs
import SkyLadder.ObsStream
import Std.Data.HashSet
import Std.Tactic.BVDecide.LRAT.Parser
open SkyLadder Std.Sat Std.Tactic.BVDecide

def parseNat! (s : String) : Nat := s.toNat!

def parseLib (path : System.FilePath) : IO (Array Obs) := do
  let txt ← IO.FS.readFile path
  let mut out := #[]
  for line in txt.splitOn "\n" do
    let ws := (line.splitOn " ").filter (· ≠ "")
    if ws.length < 2 then continue
    let m := parseNat! ws[0]!
    let edges := (ws.drop 2).map fun e =>
      match e.splitOn "-" with
      | [a, b] => (parseNat! a, parseNat! b)
      | _ => (0, 0)
    out := out.push { m, edges }
  return out

def parseStruct (n : Nat) (ws : List String) : Struc :=
  { n, bases := (ws.drop 1).map fun t =>
      match t.splitOn "," with
      | [a, b, c] => (parseNat! a, parseNat! b, parseNat! c)
      | _ => (0, 0, 0) }

def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def parseHex (s : String) : Nat := s.foldl (fun acc c => acc * 16 + hexVal c) 0

def maskToList (n m : Nat) : List Nat := (List.range n).filter (fun i => m.testBit i)

/-- Items the checker generates itself from the structure. -/
def genItems (S : Struc) : Array Item := Id.run do
  let n := S.n
  let mut out : Array Item := #[]
  -- every non-base triangle
  for a in [0:n] do
    for b in [a+1:n] do
      for c in [b+1:n] do
        if !isBase S a b c then out := out.push (.tri a b c)
  -- degree
  for v in [0:n] do
    if ((List.range n).filter (basePair S v)).length < 3 then out := out.push (.deg v)
  -- 4-cycles through two base edges
  let partners : Array (List Nat) := (Array.range n).map fun v => (List.range n).filter (basePair S v)
  for y in [0:n] do
    for x in partners[y]! do
      for z in partners[y]! do
        if x != z then
          for w in [0:n] do
            if w != x && w != y && w != z then out := out.push (.cyc x y z w)
  let be : List (Nat × Nat) := S.bases.flatMap fun (x, y, z) => [(x, y), (y, x), (y, z), (z, y), (x, z), (z, x)]
  for (x, y) in be do
    for (z, w) in be do
      if x != z && x != w && y != z && y != w then out := out.push (.cyc x y z w)
  return out

structure Stats where
  ok : Nat := 0
  bad : Nat := 0
  firstBad : String := ""

/-- Inverse of a permutation of `{0, …, n-1}` (untrusted; `symGuard` checks it). -/
def invPerm (n : Nat) (σ : List Nat) : List Nat := (List.range n).map fun y => ((List.range n).find? (fun x => σ.getD x 0 == y)).getD 0

def runOne (S : Struc) (lib : Array Obs) (cert : Array Item) (syms : List (List Nat × List Nat)) (cadical : String)
    (dir : String) (tag : String) : IO (Bool × String) := do
  let items := (genItems S ++ cert).toList
  if !(items.all (guard S lib)) then return (false, "guard failed")
  if !(syms.all (symGuard S)) then return (false, "symmetry guard failed")
  let cnf := fullCNF S lib items syms
  if cnf.any (·.isEmpty) then
    return (checkSym S lib items syms #[], "trivially unsat (empty clause)")
  let cnfPath := s!"{dir}/{tag}.cnf"
  let prfPath := s!"{dir}/{tag}.lrat"
  IO.FS.writeFile cnfPath cnf.dimacs
  let out ← IO.Process.output { cmd := cadical, args := #[cnfPath, prfPath, "--lrat", "--binary=true", "--quiet", "--shrink=0"] }
  if out.exitCode != 20 then return (false, s!"solver exit {out.exitCode}")
  let proof ← LRAT.loadLRATProof prfPath
  let ok := checkSym S lib items syms proof
  IO.FS.removeFile cnfPath
  IO.FS.removeFile prfPath
  return (ok, if ok then "" else "LRAT check failed")


/-- Solve one CNF with CaDiCaL and check its LRAT proof with Lean's verified checker. -/
def solveCheck (cnf : CNF Nat) (cadical dir tag : String) : IO Bool := do
  let cnfPath := s!"{dir}/{tag}.cnf"
  let prfPath := s!"{dir}/{tag}.lrat"
  IO.FS.writeFile cnfPath cnf.dimacs
  let out ← IO.Process.output { cmd := cadical, args := #[cnfPath, prfPath, "--lrat", "--binary=true", "--quiet", "--shrink=0"] }
  if out.exitCode != 20 then return false
  let proof ← LRAT.loadLRATProof prfPath
  let ok := LRAT.check proof cnf
  IO.FS.removeFile cnfPath
  IO.FS.removeFile prfPath
  return ok

/-- `checkSymSplit`, evaluated one conjunct at a time so that only one LRAT proof is in memory:
the guards, the coverage proof for the cubes, and one proof per cube. -/
def runSplit (S : Struc) (lib : Array Obs) (cert : Array Item) (syms : List (List Nat × List Nat))
    (cubes : List (CNF.Clause Nat)) (cadical dir tag : String) (kp : Nat := 0) (kps : Nat := 1) :
    IO (Bool × String) := do
  -- `kp`/`kps`: check only the cubes with index ≡ kp (mod kps), and the coverage proof only in
  -- part 0; the conjuncts of `checkSymSplit` are then spread over `kps` runs (default: all of them).
  let items := (genItems S ++ cert).toList
  if !(items.all (guard S lib)) then return (false, "guard failed")
  if !(syms.all (symGuard S)) then return (false, "symmetry guard failed")
  if kp == 0 then
    if !(← solveCheck (cubes.map negCube) cadical dir s!"{tag}.cov") then return (false, "cube coverage not proved")
  let F := fullCNF S lib items syms
  let mut i := 0
  for c in cubes do
    if i % kps == kp then
      if !(← solveCheck (F ++ unitsOf c) cadical dir s!"{tag}.cube") then return (false, s!"cube {i} not refuted")
    i := i + 1
  return (true, s!"split into {cubes.length} cubes")

def parseTriple (t : String) : Nat × Nat × Nat :=
  match t.splitOn "," with
  | [a, b, c] => (parseNat! a, parseNat! b, parseNat! c)
  | _ => (0, 0, 0)

/-- Levels file: lines `L k a,b,c ...`, in index order within each level. -/
def parseLevels (txt : String) : Array (Array (List (Nat × Nat × Nat))) := Id.run do
  let mut lv : Array (Array (List (Nat × Nat × Nat))) := #[]
  for line in txt.splitOn "\n" do
    match (line.splitOn " ").filter (· ≠ "") with
    | "L" :: k :: ts =>
      let k := parseNat! k
      while lv.size ≤ k do lv := lv.push #[]
      lv := lv.modify k (·.push (ts.map parseTriple))
    | _ => pure ()
  return lv

/-- Witness file: lines `W k i a b c j p0 ... p(n-1)`, grouped into `wits[k][i]`. -/
def parseWits (txt : String) (levels : Array (Array (List (Nat × Nat × Nat)))) : Array (Array (Array Wit)) := Id.run do
  let mut ws : Array (Array (Array Wit)) := levels.map (fun l => l.map (fun _ => #[]))
  for line in txt.splitOn "\n" do
    match (line.splitOn " ").filter (· ≠ "") with
    | "W" :: k :: i :: a :: b :: c :: j :: perm =>
      let k := parseNat! k; let i := parseNat! i
      let w : Wit := { i, t := (parseNat! a, parseNat! b, parseNat! c), j := parseNat! j, perm := perm.map parseNat! }
      if k < ws.size then ws := ws.modify k (fun row => if i < row.size then row.modify i (·.push w) else row)
    | _ => pure ()
  return ws


/-- `c:i.j.k` terms (variable indices repeated per exponent); `0` is the zero polynomial. -/
def parsePoly (ws : List String) : Poly :=
  ws.filterMap fun w =>
    match w.splitOn ":" with
    | [c, vs] => some ((vs.splitOn ".").filter (· ≠ "") |>.map parseNat!, c.toInt!)
    | _ => none

/-- Parse an obstruction certificate file: blocks `H idx a b c`, `P` plan lines, cases `C … X`, end `Z`. -/
def parseObsCerts (txt : String) : Std.HashMap Nat ObsCert := Id.run do
  let mut out : Std.HashMap Nat ObsCert := {}
  let mut idx := 0; let mut cur : ObsCert := default
  let mut cases : Array CaseCert := #[]; let mut steps : Array DStep := #[]
  let mut cs : CaseCert := default; let mut st : Option DStep := none
  for line in txt.splitOn "\n" do
    match (line.splitOn " ").filter (· ≠ "") with
    | ["H", i, a, b, c] => idx := parseNat! i; cur := { a := parseNat! a, b := parseNat! b, c := parseNat! c, plan := [], cases := [] }; cases := #[]
    | ["P", v, "-1"] => cur := { cur with plan := cur.plan ++ [.free (parseNat! v)] }
    | ["P", v, p, q] => cur := { cur with plan := cur.plan ++ [.cross (parseNat! v) (parseNat! p) (parseNat! q)] }
    | "C" :: ds =>
      let fv := freeVerts cur.plan
      cs := { digs := fv.zip (ds.map parseNat!), steps := [] }; steps := #[]; st := none
    | ["D"] =>
      if let some s := st then steps := steps.push s
      st := some { mults := [], pairs := [], sos := [] }
    | "M" :: i :: p => st := st.map fun s => { s with mults := s.mults ++ [(parseNat! i, parsePoly p)] }
    | ["F", u, w] => st := st.map fun s => { s with pairs := s.pairs ++ [(parseNat! u, parseNat! w)] }
    | "S" :: c :: p => st := st.map fun s => { s with sos := s.sos ++ [(c.toInt!, parsePoly p)] }
    | ["X"] =>
      if let some s := st then steps := steps.push s
      st := none; cases := cases.push { cs with steps := steps.toList }
    | ["Z"] => out := out.insert idx { cur with cases := cases.toList }
    | _ => pure ()
  return out


/-! ### Streaming readers (sorted files; any out-of-order line makes the run fail) -/

/-- Line reader with one line of look-ahead. -/
structure LineR where
  h : IO.FS.Handle
  peek : IO.Ref (Option (List String))

def LineR.mk' (path : System.FilePath) : IO LineR := do
  let h ← IO.FS.Handle.mk path .read
  return { h, peek := ← IO.mkRef none }

/-- Next nonempty line, split into words (`none` at end of file). -/
partial def LineR.next (r : LineR) : IO (Option (List String)) := do
  if let some ws ← r.peek.get then r.peek.set none; return some ws
  let line ← r.h.getLine
  if line.isEmpty then return none
  let ws := (line.trimAsciiEnd.toString.splitOn " ").filter (· ≠ "")
  if ws.isEmpty then r.next else return some ws

def LineR.unget (r : LineR) (ws : List String) : IO Unit := r.peek.set (some ws)

/-- All `L k ...` lines with level `k`, in file order (an empty array if the next level is larger).
Sets `bad` if a smaller level appears (file not sorted). Non-`L` lines are skipped, as in `parseLevels`. -/
partial def readLevel (r : LineR) (k : Nat) (bad : IO.Ref Bool) : IO (Array (List (Nat × Nat × Nat))) := do
  let mut out := #[]
  repeat
    match ← r.next with
    | none => break
    | some ws =>
      match ws with
      | "L" :: kS :: ts =>
        let k' := parseNat! kS
        if k' == k then out := out.push (ts.map parseTriple)
        else if k' > k then r.unget ws; break
        else bad.set true
      | _ => pure ()
  return out

/-- Is there an `L` line left? -/
partial def moreLevels (r : LineR) : IO Bool := do
  match ← r.next with
  | none => return false
  | some ws => r.unget ws; return true

/-- Witness row `wits[k][i]`: the `W k i ...` lines, in file order. Lines with a smaller key are
skipped (they belong to rows this run does not check, or to indices `parseWits` drops); a key
smaller than one already read sets `bad`. -/
partial def readWitRow (r : LineR) (k i : Nat) (last : IO.Ref (Nat × Nat)) (bad : IO.Ref Bool) : IO (Array Wit) := do
  let mut out := #[]
  repeat
    match ← r.next with
    | none => break
    | some ws =>
      match ws with
      | "W" :: kS :: iS :: a :: b :: c :: j :: perm =>
        let k' := parseNat! kS; let i' := parseNat! iS
        let (lk, li) ← last.get
        if k' < lk || (k' == lk && i' < li) then bad.set true
        last.set (k', i')
        if k' == k && i' == i then
          out := out.push { i := i', t := (parseNat! a, parseNat! b, parseNat! c), j := parseNat! j, perm := perm.map parseNat! }
        else if k' > k || (k' == k && i' > i) then r.unget ws; last.set (lk, li); break
      | _ => pure ()
  return out

def basesKey (l : List (Nat × Nat × Nat)) : String :=
  " ".intercalate (l.map fun (a, b, c) => s!"{a},{b},{c}")

def main (args : List String) : IO UInt32 := do
  match args with
  | ["enum", nS, levP, witP, outP] =>
    -- check the enumeration certificate and write the final structures for the per-structure stage
    let n := parseNat! nS
    let levels := parseLevels (← IO.FS.readFile levP)
    let wits := parseWits (← IO.FS.readFile witP) levels
    let ok := enumCheckF n levels wits
    let fin := finalStructs n levels
    IO.FS.writeFile outP (String.join (fin.map fun S => s!"{S.bases.length} {basesKey S.bases}\n"))
    IO.println s!"enumCheck={ok} levels={levels.size} final={fin.length}"
    return (if ok then 0 else 1)
  | ["enumS", nS, levP, witP, outP, partS, partsS] =>
    -- streaming `enumCheck`: header + `structOKF` (= `structOK`) for every structure `i ≡ part (mod parts)`
    -- of every level; with all parts passing, `enumCheck_of_structs` gives `enumCheck n levels wits = true`
    -- for `levels := parseLevels ⋯`, `wits := parseWits ⋯` of the same files. Writes `finalStructs` (part 0).
    let n := parseNat! nS; let part := parseNat! partS; let parts := parseNat! partsS
    let lr ← LineR.mk' levP; let wr ← LineR.mk' witP
    let bad ← IO.mkRef false; let last ← IO.mkRef (0, 0)
    let out ← IO.FS.Handle.mk outP .write
    let mut cur ← readLevel lr 0 bad
    let header := cur == #[[]]
    let mut k := 0; let mut okN := 0; let mut failN := 0; let mut finN := 0
    repeat
      let next ← readLevel lr (k + 1) bad
      for i in [0:cur.size] do
        if part == 0 && covers n cur[i]! then
          out.putStr s!"{cur[i]!.length} {basesKey cur[i]!}\n"; finN := finN + 1
        if i % parts != part then continue
        let wsi ← readWitRow wr k i last bad
        if structOKF n cur next wsi i then okN := okN + 1
        else failN := failN + 1
      if next.isEmpty && !(← moreLevels lr) then break
      cur := next; k := k + 1
    out.flush
    let ok := header && !(← bad.get) && failN == 0
    IO.println s!"enumS part {part}/{parts}: enumCheck={ok} levels={k+1} checked={okN} failed={failN} final={finN} sorted={!(← bad.get)}"
    return (if ok then 0 else 1)
  | ["cnf", nS, libP, certP, outP] =>
    -- write the full CNF (Lean's encoding + the block's items + lex-leader clauses) of the first block
    let n := parseNat! nS
    let lib ← parseLib libP
    let mut bases : List (Nat × Nat × Nat) := []; let mut cert : Array Item := #[]
    let mut syms : Array (List Nat × List Nat) := #[]
    for line in (← IO.FS.readFile certP).splitOn "\n" do
      match (line.splitOn " ").filter (· ≠ "") with
      | "S" :: _ :: rest => bases := rest.map parseTriple
      | ["T", h] => cert := cert.push (.trans (maskToList n (parseHex h)))
      | "O" :: i :: f => cert := cert.push (.obs (parseNat! i) (f.map parseNat!))
      | ["Q", a, u, c, w] => cert := cert.push (.cyc (parseNat! a) (parseNat! u) (parseNat! c) (parseNat! w))
      | ["R", a, c, u] => cert := cert.push (.tri (parseNat! a) (parseNat! c) (parseNat! u))
      | "A" :: σs => let σ := σs.map parseNat!; syms := syms.push (σ, invPerm n σ)
      | _ => pure ()
    let S : Struc := { n, bases }
    let items := (genItems S ++ cert).toList
    IO.FS.writeFile outP (fullCNF S lib items syms.toList).dimacs
    IO.println s!"guards={items.all (guard S lib)} syms={syms.toList.all (symGuard S)}"
    return 0
  | ["orderS", nS, libP, levP, certP, cadical, dir, partS, partsS] =>
    -- streaming per-structure stage: `checkSym` for every final structure (index ≡ part mod parts),
    -- reading certificate blocks one at a time; the enumeration check is `enumS`.
    let n := parseNat! nS; let part := parseNat! partS; let parts := parseNat! partsS
    -- optional cube split of split blocks (see `runSplit`): SKY_KPART=k SKY_KPARTS=K
    let kp := ((← IO.getEnv "SKY_KPART").bind String.toNat?).getD 0
    let kps := ((← IO.getEnv "SKY_KPARTS").bind String.toNat?).getD 1
    if kps > 1 then IO.println s!"cube part {kp}/{kps}: only cubes with index ≡ {kp} (mod {kps}){if kp == 0 then " and the coverage proof" else ""}"
    let lib ← parseLib libP
    let lr ← LineR.mk' levP; let bad ← IO.mkRef false
    let mut pending : Std.HashMap String (Nat × List (Nat × Nat × Nat)) := {}
    let mut idx := 0; let mut k := 0
    repeat
      let lv ← readLevel lr k bad
      for l in lv do
        if covers n l then
          if idx % parts == part then pending := pending.insert (basesKey l) (idx, l)
          idx := idx + 1
      if lv.isEmpty && !(← moreLevels lr) then break
      k := k + 1
    let total := pending.size
    let tag := s!"{(System.FilePath.mk certP).fileName.getD "c"}.p{part}"
    let cr ← LineR.mk' certP
    let mut key := ""; let mut cert : Array Item := #[]; let mut syms : Array (List Nat × List Nat) := #[]; let mut cubes : Array (CNF.Clause Nat) := #[]
    let mut okN := 0; let mut bad2 := 0; let mut firstBad := ""
    repeat
      match ← cr.next with
      | none => break
      | some ws =>
        match ws with
        | "S" :: _ :: rest => key := " ".intercalate rest; cert := #[]; syms := #[]; cubes := #[]
        | ["T", h] => cert := cert.push (.trans (maskToList n (parseHex h)))
        | "O" :: i :: f => cert := cert.push (.obs (parseNat! i) (f.map parseNat!))
        | ["Q", a, u, c, w] => cert := cert.push (.cyc (parseNat! a) (parseNat! u) (parseNat! c) (parseNat! w))
        | ["R", a, c, u] => cert := cert.push (.tri (parseNat! a) (parseNat! c) (parseNat! u))
        | "A" :: σs => let σ := σs.map parseNat!; syms := syms.push (σ, invPerm n σ)
        | "K" :: ls => cubes := cubes.push (ls.map fun t => match t.toInt? with
            | some z => if z > 0 then (z.toNat - 1, true) else ((-z).toNat - 1, false)
            | none => (0, true))
        | ["E"] =>
          if let some (j, l) := pending.get? key then
            let (ok, why) ← if cubes.isEmpty then runOne { n, bases := l } lib cert syms.toList cadical dir tag
              else runSplit { n, bases := l } lib cert syms.toList cubes.toList cadical dir tag kp kps
            if ok then okN := okN + 1; pending := pending.erase key
            else bad2 := bad2 + 1; if firstBad == "" then firstBad := s!"{why} (#{j}): {key}"
        | _ => pure ()
    let missing := pending.size
    if missing > 0 && firstBad == "" then firstBad := s!"no certificate for {missing} structures"
    let ok := !(← bad.get) && bad2 == 0 && missing == 0
    IO.println s!"orderS {n} part {part}/{parts}: structures={total} checked={okN} failed={bad2} missing={missing} ok={ok}"
    if !ok then IO.println s!"first failure: {firstBad}"
    return (if ok then 0 else 1)
  | ["order", nS, libP, levP, witP, certP, cadical, dir, partS, partsS] =>
    -- per-order check: every final structure (part `part` of `parts`) has a passing certificate
    let n := parseNat! nS
    let part := parseNat! partS; let parts := parseNat! partsS
    let lib ← parseLib libP
    let levels := parseLevels (← IO.FS.readFile levP)
    let wits := parseWits (← IO.FS.readFile witP) levels
    let enumOK := if part == 0 then enumCheckF n levels wits else true
    let fin := (finalStructs n levels).toArray
    -- index certificate blocks by their bases
    let txt ← IO.FS.readFile certP
    let mut blocks : Std.HashMap String (Array Item × Array (List Nat × List Nat)) := {}
    let mut key := ""; let mut cert : Array Item := #[]; let mut syms : Array (List Nat × List Nat) := #[]
    for line in txt.splitOn "\n" do
      match (line.splitOn " ").filter (· ≠ "") with
      | "S" :: _ :: rest => key := " ".intercalate rest; cert := #[]; syms := #[]
      | ["T", h] => cert := cert.push (.trans (maskToList n (parseHex h)))
      | "O" :: i :: f => cert := cert.push (.obs (parseNat! i) (f.map parseNat!))
      | ["Q", a, u, c, w] => cert := cert.push (.cyc (parseNat! a) (parseNat! u) (parseNat! c) (parseNat! w))
      | ["R", a, c, u] => cert := cert.push (.tri (parseNat! a) (parseNat! c) (parseNat! u))
      | "A" :: σs => let σ := σs.map parseNat!; syms := syms.push (σ, invPerm n σ)
      | ["E"] => blocks := blocks.insert key (cert, syms)
      | _ => pure ()
    let tag := s!"{(System.FilePath.mk certP).fileName.getD "c"}.p{part}"
    let mut okN := 0; let mut bad := 0; let mut firstBad := ""
    for idx in [0:fin.size] do
      if idx % parts != part then continue
      let S := fin[idx]!
      match blocks.get? (basesKey S.bases) with
      | none => bad := bad + 1; if firstBad == "" then firstBad := s!"no certificate: {basesKey S.bases}"
      | some (c, sy) =>
        let (ok, why) ← runOne S lib c sy.toList cadical dir tag
        if ok then okN := okN + 1 else
          bad := bad + 1; if firstBad == "" then firstBad := s!"{why}: {basesKey S.bases}"
    IO.println s!"order {n} part {part}/{parts}: enumCheck={enumOK} structures_checked={okN} failed={bad}"
    if bad > 0 then IO.println s!"first failure: {firstBad}"
    return (if enumOK && bad == 0 then 0 else 1)
  | ["obsS", libP, certP] =>
    -- streaming library check, one case at a time (`obsCheck_of_cases`): entry i is certified when its
    -- header holds and every digit pattern is covered by an accepted case of one H-block for i
    let lib ← parseLib libP
    let r ← LineR.mk' certP
    let mut done : Std.HashSet Nat := {}
    let mut idx := 0; let mut cur : ObsCert := default; let mut sawCase := false; let mut planBad := false
    let mut covered : Std.HashSet (List (Nat × Nat)) := {}
    let mut cs : CaseCert := default; let mut steps : Array DStep := #[]; let mut st : Option DStep := none
    repeat
      match ← r.next with
      | none => break
      | some ws =>
        match ws with
        | ["H", i, a, b, c] =>
          idx := parseNat! i; cur := { a := parseNat! a, b := parseNat! b, c := parseNat! c, plan := [], cases := [] }
          sawCase := false; planBad := false; covered := {}
        | ["P", v, "-1"] =>
          if sawCase then planBad := true
          cur := { cur with plan := cur.plan ++ [.free (parseNat! v)] }
        | ["P", v, p, q] =>
          if sawCase then planBad := true
          cur := { cur with plan := cur.plan ++ [.cross (parseNat! v) (parseNat! p) (parseNat! q)] }
        | "C" :: ds =>
          sawCase := true
          cs := { digs := (freeVerts cur.plan).zip (ds.map parseNat!), steps := [] }; steps := #[]; st := none
        | ["D"] =>
          if let some s := st then steps := steps.push s
          st := some { mults := [], pairs := [], sos := [] }
        | "M" :: i :: p => st := st.map fun s => { s with mults := s.mults ++ [(parseNat! i, parsePoly p)] }
        | ["F", u, w] => st := st.map fun s => { s with pairs := s.pairs ++ [(parseNat! u, parseNat! w)] }
        | "S" :: c :: p => st := st.map fun s => { s with sos := s.sos ++ [(c.toInt!, parsePoly p)] }
        | ["X"] =>
          if let some s := st then steps := steps.push s
          st := none
          let cc : CaseCert := { cs with steps := steps.toList }
          steps := #[]
          if idx < lib.size && caseOK lib[idx]! cur cc then covered := covered.insert cc.digs
        | ["Z"] =>
          if idx < lib.size && !planBad then
            let H := lib[idx]!
            let hdr := cur.a < H.m && cur.b < H.m && cur.c < H.m && cur.a != cur.b && cur.b != cur.c && cur.a != cur.c &&
              hasEdge H cur.a cur.b && hasEdge H cur.b cur.c && hasEdge H cur.a cur.c
            if hdr && (allDigs (freeVerts cur.plan)).all (covered.contains ·) then done := done.insert idx
          covered := {}
        | _ => pure ()
    let bad := (List.range lib.size).filter (!done.contains ·)
    IO.println s!"library={lib.size} certified={lib.size - bad.length} failed={bad.length} {if bad.isEmpty then "" else s!"first={bad[0]!}"}"
    return (if bad.isEmpty then 0 else 1)
  | ["obs", libP, certP] =>
    -- every library graph has an accepted non-embeddability certificate
    let lib ← parseLib libP
    let certs := parseObsCerts (← IO.FS.readFile certP)
    let mut okN := 0; let mut bad : Array Nat := #[]
    for i in [0:lib.size] do
      match certs.get? i with
      | some c => if obsCheck lib[i]! c then okN := okN + 1 else bad := bad.push i
      | none => bad := bad.push i
    IO.println s!"library={lib.size} certified={okN} failed={bad.size} {if bad.isEmpty then "" else s!"first={bad[0]!}"}"
    return (if bad.isEmpty then 0 else 1)
  | [nS, libP, certP, cadical, dir] =>
    let n := parseNat! nS
    let lib ← parseLib libP
    let txt ← IO.FS.readFile certP
    let tag := (System.FilePath.mk certP).fileName.getD "cert"
    let mut st : Stats := {}
    let mut cur : Option Struc := none
    let mut curLine := ""
    let mut cert : Array Item := #[]
    let mut syms : Array (List Nat × List Nat) := #[]
    for line in txt.splitOn "\n" do
      let ws := (line.splitOn " ").filter (· ≠ "")
      match ws with
      | "S" :: rest => cur := some (parseStruct n rest); curLine := " ".intercalate rest; cert := #[]; syms := #[]
      | "A" :: σs => let σ := σs.map parseNat!; syms := syms.push (σ, invPerm n σ)
      | ["T", h] => cert := cert.push (.trans (maskToList n (parseHex h)))
      | "O" :: i :: f => cert := cert.push (.obs (parseNat! i) (f.map parseNat!))
      | ["Q", a, u, c, w] => cert := cert.push (.cyc (parseNat! a) (parseNat! u) (parseNat! c) (parseNat! w))
      | ["R", a, c, u] => cert := cert.push (.tri (parseNat! a) (parseNat! c) (parseNat! u))
      | ["E"] =>
        match cur with
        | some S =>
          let (ok, why) ← runOne S lib cert syms.toList cadical dir tag
          if ok then st := { st with ok := st.ok + 1 }
          else st := { st with bad := st.bad + 1, firstBad := if st.firstBad == "" then s!"{why}: {curLine}" else st.firstBad }
        | none => st := { st with bad := st.bad + 1 }
        cur := none
      | ["U"] => st := { st with bad := st.bad + 1, firstBad := if st.firstBad == "" then s!"unresolved: {curLine}" else st.firstBad }; cur := none
      | _ => pure ()
    IO.println s!"checked={st.ok} failed={st.bad}"
    if st.bad > 0 then IO.println s!"first failure: {st.firstBad}"
    return (if st.bad == 0 then 0 else 1)
  | _ =>
    IO.println "usage: skycheck <n> <library> <certfile> <cadical> <workdir>"
    return 2
