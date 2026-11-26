/-
Obstruction certificates: the computable checker (no Mathlib, so the `skycheck` executable can run it).

A library graph `H` is certified non-embeddable by
* a base triangle `a b c` (its vectors are taken to be `e₁ e₂ e₃`),
* a plan placing the other vertices: `free v` (any nonzero vector is a nonzero multiple of
  `(1, x₂ᵥ, x₂ᵥ₊₁)`, `(0, 1, x₂ᵥ₊₁)` or `(0, 0, 1)`, the *digit* of `v`), or `cross v p q`
  (`v ⟂ p, q` with `p, q` non-parallel, so `v` is a nonzero multiple of `p × q`),
* for every digit assignment, a derivation: starting from the polynomials `⟨ψu, ψw⟩` of the edges
  (which vanish), each step proves an identity
      `Σ mᵢ Zᵢ = (Π |ψu × ψw|²) · Σ sⱼ hⱼ²`   with all `sⱼ > 0` and every pair `u ≠ w` placed,
  so every `hⱼ` vanishes; the case closes when some `hⱼ` is a nonzero constant.
Polynomials have integer coefficients; identities are checked by normalisation.
-/
import SkyLadder.Graph

namespace SkyLadder

abbrev Mono := List Nat
abbrev Poly := List (Mono × Int)

namespace Poly

def monoLe : Mono → Mono → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && monoLe as bs)

def combineAux : Mono × Int → Poly → Poly
  | acc, [] => [acc]
  | acc, t :: rest => if acc.1 == t.1 then combineAux (acc.1, acc.2 + t.2) rest else acc :: combineAux t rest

def combine : Poly → Poly
  | [] => []
  | t :: r => combineAux t r

def norm (p : Poly) : Poly :=
  (combine ((p.map fun t => (t.1.mergeSort, t.2)).mergeSort fun s t => monoLe s.1 t.1)).filter
    fun t => t.2 != 0

def add (p q : Poly) : Poly := norm (p ++ q)
def neg (p : Poly) : Poly := p.map fun t => (t.1, -t.2)
def sub (p q : Poly) : Poly := add p (neg q)
def mul (p q : Poly) : Poly := norm (p.flatMap fun s => q.map fun t => (s.1 ++ t.1, s.2 * t.2))
def const (c : Int) : Poly := [([], c)]
def var (i : Nat) : Poly := [([i], 1)]
def isZero (p : Poly) : Bool := (norm p).isEmpty
def isNonzeroConst (p : Poly) : Bool :=
  match norm p with
  | [(m, c)] => m.isEmpty && c != 0
  | _ => false

end Poly

/-- A vector of three polynomials. -/
abbrev PVec := Poly × Poly × Poly

def PVec.zero : PVec := ([], [], [])
def PVec.dot (u w : PVec) : Poly :=
  Poly.add (Poly.add (Poly.mul u.1 w.1) (Poly.mul u.2.1 w.2.1)) (Poly.mul u.2.2 w.2.2)
def PVec.cross (u w : PVec) : PVec :=
  (Poly.sub (Poly.mul u.2.1 w.2.2) (Poly.mul u.2.2 w.2.1),
   Poly.sub (Poly.mul u.2.2 w.1) (Poly.mul u.1 w.2.2),
   Poly.sub (Poly.mul u.1 w.2.1) (Poly.mul u.2.1 w.1))
def PVec.sqn (u w : PVec) : Poly := let c := PVec.cross u w; PVec.dot c c

/-- The template of a free vertex with digit `d`. -/
def tmpl (d v : Nat) : PVec :=
  if d = 0 then (Poly.const 1, Poly.var (2 * v), Poly.var (2 * v + 1))
  else if d = 1 then ([], Poly.const 1, Poly.var (2 * v + 1))
  else ([], [], Poly.const 1)

inductive PStep where
  | free (v : Nat)
  | cross (v p q : Nat)
  deriving Inhabited

structure DStep where
  mults : List (Nat × Poly)
  pairs : List (Nat × Nat)
  sos : List (Int × Poly)
  deriving Inhabited

structure CaseCert where
  digs : List (Nat × Nat)
  steps : List DStep
  deriving Inhabited

structure ObsCert where
  a : Nat
  b : Nat
  c : Nat
  plan : List PStep
  cases : List CaseCert
  deriving Inhabited

abbrev Env := List (Nat × PVec)

def look (env : Env) (v : Nat) : PVec :=
  match env.find? (fun e => e.1 == v) with
  | some e => e.2
  | none => PVec.zero

def hasKey (env : Env) (v : Nat) : Bool := env.any fun e => e.1 == v

def lookD (dig : List (Nat × Nat)) (v : Nat) : Nat :=
  match dig.find? (fun e => e.1 == v) with
  | some e => e.2
  | none => 0

def hasEdge (H : Obs) (u v : Nat) : Bool :=
  H.edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- Place the plan's vertices, checking the side conditions of each step. -/
def buildChk (H : Obs) (dig : List (Nat × Nat)) : List PStep → Env → Option Env
  | [], env => some env
  | .free v :: r, env =>
    if v < H.m then buildChk H dig r ((v, tmpl (lookD dig v) v) :: env) else none
  | .cross v p q :: r, env =>
    if v < H.m && hasKey env p && hasKey env q && p != q && v != p && v != q &&
        hasEdge H v p && hasEdge H v q then
      buildChk H dig r ((v, PVec.cross (look env p) (look env q)) :: env)
    else none

def sumMults (Z : List Poly) : List (Nat × Poly) → Poly
  | [] => []
  | (i, m) :: r => Poly.add (Poly.mul m (Z.getD i [])) (sumMults Z r)

def prodPairs (env : Env) : List (Nat × Nat) → Poly
  | [] => Poly.const 1
  | (u, w) :: r => Poly.mul (PVec.sqn (look env u) (look env w)) (prodPairs env r)

def sumSos : List (Int × Poly) → Poly
  | [] => []
  | (s, h) :: r => Poly.add (Poly.mul (Poly.const s) (Poly.mul h h)) (sumSos r)

def stepOK (env : Env) (Z : List Poly) (s : DStep) : Bool :=
  s.pairs.all (fun pr => hasKey env pr.1 && hasKey env pr.2 && pr.1 != pr.2) &&
  s.sos.all (fun t => decide (0 < t.1)) &&
  Poly.isZero (Poly.sub (sumMults Z s.mults) (Poly.mul (prodPairs env s.pairs) (sumSos s.sos)))

def derive (env : Env) : List Poly → List DStep → Bool
  | _, [] => false
  | Z, s :: rest =>
    stepOK env Z s && (s.sos.any (fun t => Poly.isNonzeroConst t.2) || derive env (Z ++ s.sos.map (·.2)) rest)

def baseEnv (c : ObsCert) : Env :=
  [(c.c, ([], [], Poly.const 1)), (c.b, ([], Poly.const 1, [])), (c.a, (Poly.const 1, [], []))]

def edgePolys (H : Obs) (env : Env) : List Poly :=
  H.edges.map fun e => PVec.dot (look env e.1) (look env e.2)

def caseOK (H : Obs) (c : ObsCert) (cc : CaseCert) : Bool :=
  match buildChk H cc.digs c.plan (baseEnv c) with
  | some env => derive env (edgePolys H env) cc.steps
  | none => false

def freeVerts : List PStep → List Nat
  | [] => []
  | .free v :: r => v :: freeVerts r
  | .cross _ _ _ :: r => freeVerts r

def allDigs : List Nat → List (List (Nat × Nat))
  | [] => [[]]
  | v :: r => (allDigs r).flatMap fun d => [(v, 0) :: d, (v, 1) :: d, (v, 2) :: d]

def obsCheck (H : Obs) (c : ObsCert) : Bool :=
  c.a < H.m && c.b < H.m && c.c < H.m && c.a != c.b && c.b != c.c && c.a != c.c &&
  hasEdge H c.a c.b && hasEdge H c.b c.c && hasEdge H c.a c.c &&
  (allDigs (freeVerts c.plan)).all fun d => c.cases.any fun cc => cc.digs == d && caseOK H c cc

end SkyLadder
