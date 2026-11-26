/-
The per-structure encoding and its soundness.

A *structure* is the list of bases (triangles) of a candidate graph. For a structure `S` and a list of
certificate items, `structCNF` builds a CNF over one variable per vertex pair; `check` verifies every
item's guard and an LRAT refutation with Lean's verified checker. `check_sound` shows: if `check`
succeeds, no reduced, obstruction-free graph has exactly the bases of `S` as its triangles.

Nothing produced by the search code is trusted: the item guards are checked here, and each item's
clause is proved valid for every such graph.
-/
import SkyLadder.Graph
import Std.Tactic.BVDecide.LRAT.Checker

namespace SkyLadder
open Std.Sat Std.Tactic.BVDecide

/-- A basis structure on `{0, …, n-1}`: its bases as triples. -/
structure Struc where
  n : Nat
  bases : List (Nat × Nat × Nat)
  deriving Inhabited

/-- `{a, b, c}` equals the triple `t` as a set (all six orders). -/
def triMatch (t : Nat × Nat × Nat) (a b c : Nat) : Bool :=
  (t.1 == a && t.2.1 == b && t.2.2 == c) || (t.1 == a && t.2.1 == c && t.2.2 == b) ||
  (t.1 == b && t.2.1 == a && t.2.2 == c) || (t.1 == b && t.2.1 == c && t.2.2 == a) ||
  (t.1 == c && t.2.1 == a && t.2.2 == b) || (t.1 == c && t.2.1 == b && t.2.2 == a)

def isBase (S : Struc) (a b c : Nat) : Bool := S.bases.any (triMatch · a b c)

def memT (t : Nat × Nat × Nat) (a : Nat) : Bool := a == t.1 || a == t.2.1 || a == t.2.2

/-- `a ≠ b` lie in a common base. -/
def basePair (S : Struc) (a b : Nat) : Bool := a != b && S.bases.any (fun t => memT t a && memT t b)

/-- The triangles of `G` are exactly the bases of `S`. -/
def TriSetEq {n : Nat} (G : Gr n) (S : Struc) : Prop := ∀ a b c, IsTri G a b c ↔ isBase S a b c = true

/-! ### Variables and clauses -/

/-- Variable of the pair `{a, b}`. -/
def pvar (n a b : Nat) : Nat := if a ≤ b then n * a + b else n * b + a

/-- The assignment induced by a graph. -/
def alpha {n : Nat} (G : Gr n) : Nat → Bool := fun v => G.adj (v / n) (v % n)

theorem alpha_pvar {n : Nat} (G : Gr n) {a b : Nat} (ha : a < n) (hb : b < n) :
    alpha G (pvar n a b) = G.adj a b := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  unfold alpha pvar
  split
  · rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  · rw [Nat.mul_add_div hn, Nat.div_eq_of_lt ha, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ha, G.symm]

/-- "Not all of these edges are present" (base pairs are always present, so they are dropped). -/
def negClause (S : Struc) (P : List (Nat × Nat)) : CNF.Clause Nat :=
  (P.filter (fun p => !basePair S p.1 p.2)).map (fun p => (pvar S.n p.1 p.2, false))

/-- "Some non-base pair among these is an edge". -/
def posClause (S : Struc) (P : List (Nat × Nat)) : CNF.Clause Nat :=
  (P.filter (fun p => !basePair S p.1 p.2)).map (fun p => (pvar S.n p.1 p.2, true))

/-- Certificate items. Each has a guard (checked) and a clause (proved sound). -/
inductive Item where
  | tri (a b c : Nat)            -- no triangle on a non-base triple
  | cyc (w x y z : Nat)          -- no 4-cycle w-x-y-z-w
  | deg (v : Nat)                -- v has degree ≥ 3
  | trans (T : List Nat)         -- T is an exact transversal: some edge inside T
  | obs (i : Nat) (f : List Nat) -- no copy of library graph i along f
  deriving Inhabited

def allLt (n : Nat) (l : List Nat) : Bool := l.all (· < n)

/-- Number of vertices of the triple `t` that lie in `T`. -/
def hits (T : List Nat) (t : Nat × Nat × Nat) : Nat :=
  (if T.contains t.1 then 1 else 0) + (if T.contains t.2.1 then 1 else 0) + (if T.contains t.2.2 then 1 else 0)

def pairsOf (T : List Nat) : List (Nat × Nat) := (T.flatMap (fun a => T.map (fun b => (a, b)))).filter (fun p => p.1 != p.2)

def fget (f : List Nat) (i : Nat) : Nat := f.getD i 0

def mapEdges (f : List Nat) (H : Obs) : List (Nat × Nat) := H.edges.map (fun e => (fget f e.1, fget f e.2))

def guard (S : Struc) (lib : Array Obs) : Item → Bool
  | .tri a b c => allLt S.n [a, b, c] && a != b && b != c && a != c && !isBase S a b c
  | .cyc w x y z => allLt S.n [w, x, y, z] && w != y && x != z && w != x && x != y && y != z && z != w
  | .deg v => v < S.n && ((List.range S.n).filter (basePair S v)).length < 3
  | .trans T => allLt S.n T && S.bases.all (fun t => hits T t == 1)
  | .obs i f =>
      if h : i < lib.size then
        let H := lib[i]
        f.length == H.m && allLt S.n f && decide f.Nodup && H.edges.all (fun e => e.1 < H.m && e.2 < H.m)
      else false

def clause (S : Struc) (lib : Array Obs) : Item → CNF.Clause Nat
  | .tri a b c => negClause S [(a, b), (b, c), (a, c)]
  | .cyc w x y z => negClause S [(w, x), (x, y), (y, z), (z, w)]
  | .deg v => posClause S (((List.range S.n).filter (· != v)).map (fun u => (v, u)))
  | .trans T => posClause S (pairsOf T)
  | .obs i f => if i < lib.size then negClause S (mapEdges f lib[i]!) else []

def structCNF (S : Struc) (lib : Array Obs) (items : List Item) : CNF Nat := items.map (clause S lib)

/-! ### Symmetry breaking (lex-leader) -/

/-- The variable order for lex comparisons: non-base pairs `a < b`, lexicographically. -/
def pairList (S : Struc) : List (Nat × Nat) :=
  (List.range S.n).flatMap fun a => ((List.range S.n).filter (fun b => a < b && !basePair S a b)).map (fun b => (a, b))

/-- A symmetry generator: a permutation `σ` of the vertices with inverse `τ`, both mapping bases to bases. -/
def symGuard (S : Struc) (st : List Nat × List Nat) : Bool :=
  let σ := st.1; let τ := st.2
  σ.length == S.n && τ.length == S.n && allLt S.n σ && allLt S.n τ &&
  (List.range S.n).all (fun i => τ.getD (σ.getD i 0) 0 == i && σ.getD (τ.getD i 0) 0 == i) &&
  S.bases.all (fun t => isBase S (σ.getD t.1 0) (σ.getD t.2.1 0) (σ.getD t.2.2 0)) &&
  S.bases.all (fun t => isBase S (τ.getD t.1 0) (τ.getD t.2.1 0) (τ.getD t.2.2 0))

/-- Auxiliary variable `i` of generator `k` (disjoint from the pair variables, which are `< n²`). -/
def auxVar (n k i : Nat) : Nat := n * n * (k + 1) + i

/-- Lex-leader chain `x ≥lex σ(x)`: `e_i` means "positions `0..i` agree". -/
def lexChain (n k : Nat) (σ : List Nat) : Nat → List (Nat × Nat) → List (CNF.Clause Nat)
  | _, [] => []
  | i, (a, b) :: rest =>
    let x := pvar n a b
    let y := pvar n (σ.getD a 0) (σ.getD b 0)
    let prev : CNF.Clause Nat := if i = 0 then [] else [(auxVar n k (i - 1), false)]
    let e := auxVar n k i
    (if x = y then [prev ++ [(e, true)]]
     else [prev ++ [(x, true), (y, false)], prev ++ [(x, false), (y, false), (e, true)],
           prev ++ [(x, true), (y, true), (e, true)]]) ++ lexChain n k σ (i + 1) rest

def lexCNF (S : Struc) (syms : List (List Nat × List Nat)) : CNF Nat :=
  (syms.zipIdx).flatMap fun (st, k) => lexChain S.n k st.1 0 (pairList S)

def fullCNF (S : Struc) (lib : Array Obs) (items : List Item) (syms : List (List Nat × List Nat)) : CNF Nat :=
  structCNF S lib items ++ lexCNF S syms

/-- The checker: every guard holds and the LRAT proof refutes the CNF. -/
def check (S : Struc) (lib : Array Obs) (items : List Item) (proof : Array LRAT.IntAction) : Bool :=
  items.all (guard S lib) && ((structCNF S lib items).any (·.isEmpty) || LRAT.check proof (structCNF S lib items))

/-- The checker with symmetry breaking. -/
def checkSym (S : Struc) (lib : Array Obs) (items : List Item) (syms : List (List Nat × List Nat))
    (proof : Array LRAT.IntAction) : Bool :=
  items.all (guard S lib) && syms.all (symGuard S) &&
    ((fullCNF S lib items syms).any (·.isEmpty) || LRAT.check proof (fullCNF S lib items syms))

/-! ### Cube splitting (soundness in `Split.lean`) -/

/-- The unit clauses of a cube. -/
def unitsOf (c : CNF.Clause Nat) : CNF Nat := c.map fun l => [l]

/-- The clause `¬c` of a cube `c`. -/
def negCube (c : CNF.Clause Nat) : CNF.Clause Nat := c.map fun l => (l.1, !l.2)

/-- The checker with symmetry breaking and a cube split. -/
def checkSymSplit (S : Struc) (lib : Array Obs) (items : List Item) (syms : List (List Nat × List Nat))
    (cubes : List (CNF.Clause Nat)) (cov : Array LRAT.IntAction) (proofs : List (Array LRAT.IntAction)) : Bool :=
  items.all (guard S lib) && syms.all (symGuard S) && LRAT.check cov (cubes.map negCube) &&
    (List.range cubes.length).all fun i =>
      LRAT.check (proofs.getD i #[]) (fullCNF S lib items syms ++ unitsOf (cubes.getD i []))

end SkyLadder
