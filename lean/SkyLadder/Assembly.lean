/-
Assembly: the target theorem from two combinatorial facts.

* `hlib`: no graph of the obstruction library embeds weakly in ℝ³ (certified separately);
* `hcomb n`: no graph on `n` vertices is reduced, has every vertex in a triangle, and avoids the
  library (certified per order by structure enumeration plus per-structure LRAT checks).

The induction over the number of vectors supplies the minimality used by `reduce`.
-/
import SkyLadder.Reduction

namespace SkyLadder

/-- The per-order combinatorial statement certified by the computation. -/
def CombOrder (lib : Array Obs) (n : Nat) : Prop :=
  ∀ G : Gr n, Reduced G → InTri G → ObsFree G lib → False

theorem noKS_of_comb (N : Nat) (lib : Array Obs) (hlib : ∀ H ∈ lib.toList, ¬ WeakEmb H)
    (hcomb : ∀ n, n ≤ N → CombOrder lib n) : NoKSUpTo N := by
  intro V hV
  induction h : V.card using Nat.strong_induction_on generalizing V with
  | _ k ih =>
    intro hKS
    have hmin : ∀ W : Finset V3, W.card < V.card → ¬ IsKS W := by
      intro W hW
      rw [h] at hW
      exact ih W.card hW W (by omega) rfl
    obtain ⟨hR, hT, hC⟩ := reduce hKS hmin
    exact hcomb V.card hV (orthGraph V) hR hT (fun H hH hcont => hlib H hH (hC H hcont))

end SkyLadder
