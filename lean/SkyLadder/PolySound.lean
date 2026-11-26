/-
Soundness of the polynomial arithmetic in `ObsDefs`: evaluation at a real point commutes with
normalisation, addition, multiplication; `isZero` polynomials evaluate to `0`; and the vector
operations evaluate to the inner product and the cross product in ℝ³.
-/
import SkyLadder.ObsDefs
import SkyLadder.Spec
import Mathlib.LinearAlgebra.CrossProduct

namespace SkyLadder
open Poly

noncomputable section

def evM (x : ℕ → ℝ) (m : Mono) : ℝ := (m.map x).prod
def evP (x : ℕ → ℝ) (p : Poly) : ℝ := (p.map fun t => (t.2 : ℝ) * evM x t.1).sum

variable (x : ℕ → ℝ)

@[simp] theorem evP_nil : evP x [] = 0 := rfl
@[simp] theorem evP_cons (t : Mono × Int) (p : Poly) : evP x (t :: p) = t.2 * evM x t.1 + evP x p := by
  simp [evP]

theorem evP_append (p q : Poly) : evP x (p ++ q) = evP x p + evP x q := by
  induction p with
  | nil => simp
  | cons t p ih => simp [ih, add_assoc]

theorem evM_append (m m' : Mono) : evM x (m ++ m') = evM x m * evM x m' := by
  simp [evM]

theorem evP_perm {p q : Poly} (h : p.Perm q) : evP x p = evP x q := by
  unfold evP; exact (h.map _).sum_eq

theorem evM_perm {m m' : Mono} (h : m.Perm m') : evM x m = evM x m' := by
  unfold evM; exact (h.map _).prod_eq

theorem evP_combineAux (acc : Mono × Int) (p : Poly) :
    evP x (combineAux acc p) = acc.2 * evM x acc.1 + evP x p := by
  induction p generalizing acc with
  | nil => simp [combineAux]
  | cons t rest ih =>
    unfold combineAux
    split
    · rename_i h
      have h' : acc.1 = t.1 := by simpa using h
      rw [ih]; simp [h']; ring
    · simp [ih]

theorem evP_combine (p : Poly) : evP x (combine p) = evP x p := by
  cases p with
  | nil => rfl
  | cons t r => simp [combine, evP_combineAux]

theorem evP_filter (p : Poly) : evP x (p.filter fun t => t.2 != 0) = evP x p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    by_cases h : t.2 = 0
    · simp [h, ih]
    · simp [h, ih]

theorem evP_sortMono (p : Poly) : evP x (p.map fun t => (t.1.mergeSort, t.2)) = evP x p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [List.map_cons, evP_cons, ih]
    rw [evM_perm x (List.mergeSort_perm _ _)]

theorem evP_norm (p : Poly) : evP x (Poly.norm p) = evP x p := by
  unfold Poly.norm
  rw [evP_filter, evP_combine, evP_perm x (List.mergeSort_perm _ _), evP_sortMono]

theorem evP_add (p q : Poly) : evP x (add p q) = evP x p + evP x q := by
  simp [add, evP_norm, evP_append]

theorem evP_neg (p : Poly) : evP x (neg p) = - evP x p := by
  induction p with
  | nil => simp [neg]
  | cons t p ih =>
    simp only [neg, List.map_cons, evP_cons] at *
    rw [ih]; push_cast; ring

theorem evP_sub (p q : Poly) : evP x (sub p q) = evP x p - evP x q := by
  simp [sub, evP_add, evP_neg, sub_eq_add_neg]

theorem evP_mulTerm (s : Mono × Int) (q : Poly) :
    evP x (q.map fun t => (s.1 ++ t.1, s.2 * t.2)) = s.2 * evM x s.1 * evP x q := by
  induction q with
  | nil => simp
  | cons t q ih =>
    simp only [List.map_cons, evP_cons, ih, evM_append]; push_cast; ring

theorem evP_mul (p q : Poly) : evP x (mul p q) = evP x p * evP x q := by
  unfold mul; rw [evP_norm]
  induction p with
  | nil => simp
  | cons s p ih =>
    rw [List.flatMap_cons, evP_append, evP_mulTerm, ih, evP_cons]; ring

@[simp] theorem evP_const (c : Int) : evP x (const c) = c := by simp [const, evM]
@[simp] theorem evP_var (i : ℕ) : evP x (var i) = x i := by simp [var, evM]

theorem evP_of_isZero {p : Poly} (h : isZero p = true) : evP x p = 0 := by
  rw [← evP_norm]; unfold isZero at h
  rw [List.isEmpty_iff.1 h]; rfl

theorem evP_of_isNonzeroConst {p : Poly} (h : isNonzeroConst p = true) : evP x p ≠ 0 := by
  rw [← evP_norm]; unfold isNonzeroConst at h
  split at h
  · rename_i m c hn
    rw [hn]; simp only [Bool.and_eq_true, List.isEmpty_iff, bne_iff_ne, ne_eq] at h
    obtain ⟨rfl, hc⟩ := h
    simp [evM, hc]
  · simp at h

/-! ### Vectors -/

def evV (u : PVec) : V3 := WithLp.toLp 2 ![evP x u.1, evP x u.2.1, evP x u.2.2]

/-- The cross product on ℝ³. -/
def cr (a b : V3) : V3 := WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

theorem inner_eq3 (a b : V3) :
    inner ℝ a b = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]; ring

theorem inner_evV (u w : PVec) : inner ℝ (evV x u) (evV x w) = evP x (PVec.dot u w) := by
  rw [inner_eq3]; simp [evV, PVec.dot, evP_add, evP_mul]

theorem evV_cross (u w : PVec) : evV x (PVec.cross u w) = cr (evV x u) (evV x w) := by
  simp only [evV, cr, PVec.cross, cross_apply, evP_sub, evP_mul]
  simp

theorem evV_zero : evV x PVec.zero = 0 := by
  ext i; fin_cases i <;> simp [evV, PVec.zero]

theorem inner_cr_left (a b : V3) : inner ℝ a (cr a b) = 0 := by
  rw [inner_eq3]; simp [cr, cross_apply]; ring

theorem inner_cr_right (a b : V3) : inner ℝ b (cr a b) = 0 := by
  rw [inner_eq3]; simp [cr, cross_apply]; ring

theorem cr_ne_zero {a b : V3} (h : NonPar a b) : cr a b ≠ 0 := by
  have hli : LinearIndependent ℝ ![a.ofLp, b.ofLp] := by
    have := h.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).ker
    convert this using 1
    ext i j; fin_cases i <;> rfl
  have hc := crossProduct_ne_zero_iff_linearIndependent.2 hli
  intro h0; apply hc
  have := congrArg WithLp.ofLp h0
  simpa [cr] using this

theorem evP_sqn_pos {u w : PVec} (h : NonPar (evV x u) (evV x w)) : 0 < evP x (PVec.sqn u w) := by
  unfold PVec.sqn
  rw [← inner_evV, evV_cross]
  exact real_inner_self_pos.2 (cr_ne_zero h)

end

end SkyLadder
