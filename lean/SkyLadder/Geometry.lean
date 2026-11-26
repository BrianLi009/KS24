/-
The one fact about ℝ³ the search uses: two non-parallel vectors have, up to scale, a single common
orthogonal direction. Hence an orthogonality graph of pairwise non-parallel vectors has no 4-cycle.
-/
import SkyLadder.Spec
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace SkyLadder
open Module Submodule

theorem common_perp {a c b d : V3} (hac : NonPar a c)
    (hab : Orth a b) (hcb : Orth c b) (had : Orth a d) (hcd : Orth c d) : ¬ NonPar b d := by
  intro hbd
  set K : Submodule ℝ V3 := span ℝ (Set.range ![a, c])
  have hK : finrank ℝ K = 2 := by simpa using finrank_span_eq_card hac
  have hE : finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
  have hKo : finrank ℝ Kᗮ = 1 := by have := K.finrank_add_finrank_orthogonal; omega
  have hsub : span ℝ (Set.range ![b, d]) ≤ Kᗮ := by
    have hortho : K ⟂ span ℝ (Set.range ![b, d]) := by
      rw [isOrtho_span]
      rintro u ⟨i, rfl⟩ v ⟨j, rfl⟩
      fin_cases i <;> fin_cases j <;> simpa [Orth] using ‹_›
    exact (isOrtho_comm.1 hortho).le
  have h2 : finrank ℝ (span ℝ (Set.range ![b, d])) = 2 := by simpa using finrank_span_eq_card hbd
  have := Submodule.finrank_mono hsub
  omega

end SkyLadder
