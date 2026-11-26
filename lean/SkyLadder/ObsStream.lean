/-
Case-by-case form of `obsCheck` (used by the streaming checker `skycheck obsS`): `caseOK` does not
look at `c.cases`, so a certificate is accepted as soon as the header holds and every digit pattern
is covered by some accepted case.
-/
import SkyLadder.ObsDefs

namespace SkyLadder

theorem caseOK_cases (H : Obs) (c : ObsCert) (L : List CaseCert) (cc : CaseCert) :
    caseOK H { c with cases := L } cc = caseOK H c cc := rfl

theorem obsCheck_of_cases (H : Obs) (c : ObsCert) (L : List CaseCert)
    (hh : (c.a < H.m && c.b < H.m && c.c < H.m && c.a != c.b && c.b != c.c && c.a != c.c &&
      hasEdge H c.a c.b && hasEdge H c.b c.c && hasEdge H c.a c.c) = true)
    (hc : ∀ d ∈ allDigs (freeVerts c.plan), ∃ cc ∈ L, cc.digs = d ∧ caseOK H c cc = true) :
    obsCheck H { c with cases := L } = true := by
  unfold obsCheck
  simp only [Bool.and_eq_true] at hh ⊢
  refine ⟨hh, ?_⟩
  rw [List.all_eq_true]
  intro d hd
  obtain ⟨cc, hcc, hdig, hok⟩ := hc d hd
  rw [List.any_eq_true]
  exact ⟨cc, hcc, by simp [hdig, caseOK_cases, hok]⟩

end SkyLadder
