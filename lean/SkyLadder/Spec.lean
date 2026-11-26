/-
The statement. This file is the part of the development a reader must check by hand.

A *KS set* in ℝ³ is a finite set of nonzero, pairwise non-parallel vectors with no 010-colouring:
a map to {0, 1} such that no two orthogonal vectors are both 1 and every three mutually orthogonal
vectors (an orthonormal basis, after scaling) contain a 1.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace SkyLadder

/-- Euclidean 3-space. -/
abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- Two vectors are non-parallel when they are linearly independent (in particular both nonzero). -/
def NonPar (x y : V3) : Prop := LinearIndependent ℝ ![x, y]

/-- `V` is a set of pairwise non-parallel vectors. -/
def Admissible (V : Finset V3) : Prop := ∀ x ∈ V, ∀ y ∈ V, x ≠ y → NonPar x y

def Orth (x y : V3) : Prop := inner ℝ x y = 0

/-- A 010-colouring of `V`. -/
def VColouring (V : Finset V3) (f : V3 → Bool) : Prop :=
  (∀ x ∈ V, ∀ y ∈ V, Orth x y → ¬ (f x = true ∧ f y = true)) ∧
  (∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → y ≠ z → x ≠ z → Orth x y → Orth y z → Orth x z →
      f x = true ∨ f y = true ∨ f z = true)

/-- A KS set: admissible and not 010-colourable. -/
def IsKS (V : Finset V3) : Prop := Admissible V ∧ ¬ ∃ f, VColouring V f

/-- **Target theorem**: there is no KS set in ℝ³ with at most `N` vectors. -/
def NoKSUpTo (N : Nat) : Prop := ∀ V : Finset V3, V.card ≤ N → ¬ IsKS V

end SkyLadder
