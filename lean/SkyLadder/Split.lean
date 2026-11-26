import SkyLadder.LexSound

/-!
# Cube splitting

A hard per-structure formula `F` may be closed by a list of cubes (conjunctions of literals):
one LRAT proof shows that every assignment satisfies some cube (the negated cubes are jointly
unsatisfiable), and one LRAT proof per cube refutes `F` together with that cube's unit clauses.
-/

open Std.Sat Std.Tactic.BVDecide

namespace SkyLadder

/-- If the cubes cover every assignment and each cube refutes `F`, then `F` is unsatisfiable. -/
theorem unsat_of_cubes (F : CNF Nat) (cubes : List (CNF.Clause Nat))
    (hcov : CNF.Unsat (cubes.map negCube)) (hc : ∀ c ∈ cubes, CNF.Unsat (F ++ unitsOf c)) :
    CNF.Unsat F := by
  intro a
  cases hF : CNF.eval a F with
  | false => rfl
  | true =>
    exfalso
    have h1 := hcov a
    unfold CNF.eval at h1
    rw [List.all_eq_false] at h1
    obtain ⟨d, hd, hde⟩ := h1
    rw [List.mem_map] at hd
    obtain ⟨c, hcm, rfl⟩ := hd
    have hu : CNF.eval a (unitsOf c) = true := by
      unfold unitsOf CNF.eval
      rw [List.all_map, List.all_eq_true]
      intro l hl
      have hneg : ¬ (CNF.Clause.eval a (negCube c) = true) := hde
      unfold negCube CNF.Clause.eval at hneg
      rw [List.any_map, List.any_eq_true] at hneg
      have : ¬ (a l.1 == !l.2) = true := fun h => hneg ⟨l, hl, h⟩
      simp only [Function.comp, CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
      cases h2 : a l.1 <;> cases h3 : l.2 <;> simp_all
    have h2 := hc c hcm a
    rw [CNF.eval_append, hF, hu] at h2
    exact absurd h2 (by decide)

theorem checkSymSplit_sound {S : Struc} {lib : Array Obs} {items : List Item}
    {syms : List (List ℕ × List ℕ)} {cubes : List (CNF.Clause Nat)} {cov : Array LRAT.IntAction}
    {proofs : List (Array LRAT.IntAction)} (h : checkSymSplit S lib items syms cubes cov proofs = true)
    (G : Gr S.n) (hR : Reduced G) (hT : TriSetEq G S) (hO : ObsFree G lib) : False := by
  unfold checkSymSplit at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hg, hs⟩, hcov⟩, hall⟩ := h
  obtain ⟨β, hsat⟩ := fullCNF_sat hg hs G hR hT hO
  have hun : CNF.Unsat (fullCNF S lib items syms) := by
    apply unsat_of_cubes _ cubes (LRAT.check_sound cov _ hcov)
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have := List.all_eq_true.1 hall i (List.mem_range.2 hi)
    have hgd : cubes.getD i [] = cubes[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hgd] at this
    exact LRAT.check_sound _ _ this
  rw [hun β] at hsat
  exact absurd hsat (by decide)

/-- All structures of `L` are closed by the verified checker with symmetry breaking: each by one
LRAT proof, or by a cube split with one LRAT proof per cube. -/
def AllCheckedSym (lib : Array Obs) (L : List Struc) : Prop :=
  ∀ S ∈ L, ∃ items syms, (∃ proof, checkSym S lib items syms proof = true) ∨
    (∃ cubes cov proofs, checkSymSplit S lib items syms cubes cov proofs = true)

theorem combOrder_of_sym {n : ℕ} {lib : Array Obs} {L : List Struc} (hE : EnumComplete n L)
    (hC : AllCheckedSym lib L) : CombOrder lib n := by
  intro G hR hT hO
  obtain ⟨hsq, hdeg, hncol⟩ := hR
  obtain ⟨S, hSL, r, hS, hTS⟩ := hE G hsq hT
  obtain ⟨items, syms, hchk⟩ := hC S hSL
  obtain ⟨m, bases⟩ := S
  simp only at hS
  subst hS
  have hR' := And.intro (relabel_squarefree r hsq) (And.intro (relabel_minDeg r hdeg) (relabel_not_colourable r hncol))
  rcases hchk with ⟨proof, h⟩ | ⟨cubes, cov, proofs, h⟩
  · exact checkSym_sound h (relabel G r) hR' hTS (relabel_obsFree r hO)
  · exact checkSymSplit_sound h (relabel G r) hR' hTS (relabel_obsFree r hO)

end SkyLadder
