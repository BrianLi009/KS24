/-
Computational part of the enumeration certificate checker (no Mathlib, so the checker binary stays small).
Semantics and soundness: `Enum.lean`, `EnumSound.lean`.
-/
import SkyLadder.Encode

namespace SkyLadder

abbrev ℕ := Nat

/-- Collinearity table of a list of triples (`a ≠ b` in a common triple). -/
def colB (l : List (ℕ × ℕ × ℕ)) (a b : ℕ) : Bool := a != b && l.any (fun t => memT t a && memT t b)

/-- Collinearity after adding the triple `t`. -/
def colB' (l : List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) (a b : ℕ) : Bool := colB (t :: l) a b

/-- The three pairs of a triple, both orientations. -/
def triPairs (t : ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  [(t.1, t.2.1), (t.2.1, t.1), (t.2.1, t.2.2), (t.2.2, t.2.1), (t.1, t.2.2), (t.2.2, t.1)]

/-- `true` unless adding `t` to `l` visibly breaks validity: a pair of `t` already collinear, a new
4-cycle through a pair of `t`, or a new collinear triangle other than `t` itself. -/
def maybeValid (n : ℕ) (l : List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) : Bool :=
  (triPairs t).all (fun p => !colB l p.1 p.2) &&
  (triPairs t).all (fun p =>
    (List.range n).all (fun c => (List.range n).all (fun d =>
      !(p.1 != c && p.2 != d && colB' l t p.2 c && colB' l t c d && colB' l t d p.1)))) &&
  (triPairs t).all (fun p =>
    (List.range n).all (fun c => !(colB' l t p.1 c && colB' l t p.2 c) || memT t c))

/-- Candidate new bases: all `a < b < c < n`. -/
def cands (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun a => (List.range n).flatMap fun b => (List.range n).filterMap fun c =>
    if a < b ∧ b < c then some (a, b, c) else none

/-- A permutation of `{0, …, n-1}` given as the list of images. -/
def permOK (n : ℕ) (perm : List ℕ) : Bool := perm.length == n && perm.all (· < n) && decide perm.Nodup

def applyP (perm : List ℕ) (x : ℕ) : ℕ := perm.getD x x

def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let l := [a, b, c].mergeSort
  (l.getD 0 0, l.getD 1 0, l.getD 2 0)

def imageT (perm : List ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := sort3 (applyP perm t.1) (applyP perm t.2.1) (applyP perm t.2.2)

def lexLe (s t : ℕ × ℕ × ℕ) : Bool :=
  s.1 < t.1 || (s.1 == t.1 && (s.2.1 < t.2.1 || (s.2.1 == t.2.1 && s.2.2 ≤ t.2.2)))

/-- Image of a list of triples under `perm`, normalised (each triple sorted, list sorted). -/
def imageL (perm : List ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) := (l.map (imageT perm)).mergeSort lexLe

/-- A witness: extending structure `i` of level `k` by `t` is mapped by `perm` onto structure `j` of level `k+1`. -/
structure Wit where
  i : ℕ
  t : ℕ × ℕ × ℕ
  j : ℕ
  perm : List ℕ
  deriving Inhabited

def findWit (ws : Array Wit) (t : ℕ × ℕ × ℕ) : Option Wit := ws.find? (fun w => w.t == t)

/-- Check level `k`: every possibly-valid extension of every structure has a correct witness.
`ws[i]` holds the witnesses for structure `i`. -/
def levelOK (n : ℕ) (cur next : Array (List (ℕ × ℕ × ℕ))) (ws : Array (Array Wit)) : Bool :=
  (List.range cur.size).all fun i =>
    (cands n).all fun t =>
      !maybeValid n cur[i]! t ||
        match findWit (ws[i]?.getD #[]) t with
        | none => false
        | some w => permOK n w.perm && w.j < next.size && imageL w.perm (t :: cur[i]!) == next[w.j]!

def enumCheck (n : ℕ) (levels : Array (Array (List (ℕ × ℕ × ℕ)))) (wits : Array (Array (Array Wit))) : Bool :=
  levels.size > 0 && levels[0]! == #[[]] && wits.size == levels.size &&
  (List.range levels.size).all fun k => levelOK n levels[k]! (levels[k+1]?.getD #[]) wits[k]!


/-- Every vertex lies in some triple. -/
def covers (n : ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool := (List.range n).all (fun v => l.any (fun t => memT t v))

/-- The structures the per-structure checks must close: the covering families of all levels. -/
def finalStructs (n : ℕ) (levels : Array (Array (List (ℕ × ℕ × ℕ)))) : List Struc :=
  ((levels.toList.flatMap (·.toList)).filter (covers n)).map (fun l => { n, bases := l })


/-! ### Fast check: a collinearity table per structure (`enumCheckF = enumCheck`, see `EnumFast.lean`) -/

/-- Collinearity table of `l`, entry `n * a + b`. -/
def colTab (n : ℕ) (l : List (ℕ × ℕ × ℕ)) : Array Bool :=
  Array.ofFn (n := n * n) fun k => colB l (k.1 / n) (k.1 % n)

def colTL (n : ℕ) (tab : Array Bool) (l : List (ℕ × ℕ × ℕ)) (a b : ℕ) : Bool :=
  if a < n ∧ b < n then tab.getD (n * a + b) false else colB l a b

def colF (n : ℕ) (tab : Array Bool) (l : List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) (a b : ℕ) : Bool :=
  colTL n tab l a b || (a != b && memT t a && memT t b)

def maybeValidF (n : ℕ) (tab : Array Bool) (l : List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) : Bool :=
  (triPairs t).all (fun p => !colTL n tab l p.1 p.2) &&
  (triPairs t).all (fun p =>
    (List.range n).all (fun c => (List.range n).all (fun d =>
      !(p.1 != c && p.2 != d && colF n tab l t p.2 c && colF n tab l t c d && colF n tab l t d p.1)))) &&
  (triPairs t).all (fun p =>
    (List.range n).all (fun c => !(colF n tab l t p.1 c && colF n tab l t p.2 c) || memT t c))

def levelOKF (n : ℕ) (cur next : Array (List (ℕ × ℕ × ℕ))) (ws : Array (Array Wit)) : Bool :=
  (List.range cur.size).all fun i =>
    let tab := colTab n cur[i]!
    (cands n).all fun t =>
      !maybeValidF n tab cur[i]! t ||
        match findWit (ws[i]?.getD #[]) t with
        | none => false
        | some w => permOK n w.perm && w.j < next.size && imageL w.perm (t :: cur[i]!) == next[w.j]!

def enumCheckF (n : ℕ) (levels : Array (Array (List (ℕ × ℕ × ℕ)))) (wits : Array (Array (Array Wit))) : Bool :=
  levels.size > 0 && levels[0]! == #[[]] && wits.size == levels.size &&
  (List.range levels.size).all fun k => levelOKF n levels[k]! (levels[k+1]?.getD #[]) wits[k]!

/-! ### Per-structure form (used by the streaming checker; `levelOK_eq_structs` in `EnumFast.lean`) -/

/-- The check of structure `i` of a level, given its witness row `wsi` (the body of `levelOK`). -/
def structOK (n : ℕ) (cur next : Array (List (ℕ × ℕ × ℕ))) (wsi : Array Wit) (i : ℕ) : Bool :=
  (cands n).all fun t =>
    !maybeValid n cur[i]! t ||
      match findWit wsi t with
      | none => false
      | some w => permOK n w.perm && w.j < next.size && imageL w.perm (t :: cur[i]!) == next[w.j]!

def structOKF (n : ℕ) (cur next : Array (List (ℕ × ℕ × ℕ))) (wsi : Array Wit) (i : ℕ) : Bool :=
  let tab := colTab n cur[i]!
  (cands n).all fun t =>
    !maybeValidF n tab cur[i]! t ||
      match findWit wsi t with
      | none => false
      | some w => permOK n w.perm && w.j < next.size && imageL w.perm (t :: cur[i]!) == next[w.j]!

end SkyLadder
