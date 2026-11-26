/-
The final theorem: certified runs imply the bound.

`OrderCertified lib n` is what one run of `skycheck enum` + `skycheck order` establishes for order `n`:
a level certificate accepted by `enumCheck`, and for every final structure a certificate accepted by
`checkSym`. (The trusted step is that the compiled checker evaluates these Lean functions correctly.)
-/
import SkyLadder.EnumSound
import SkyLadder.LexSound
import SkyLadder.Split
import SkyLadder.ObsSound
import SkyLadder.EnumFast

namespace SkyLadder

def OrderCertified (lib : Array Obs) (n : ℕ) : Prop :=
  ∃ levels wits, enumCheck n levels wits = true ∧ AllCheckedSym lib (finalStructs n levels)

/-- What the executable computes: the fast enumeration check (`enumCheckF = enumCheck`). -/
theorem orderCertified_of_fast {lib : Array Obs} {n : ℕ} {levels : Array (Array (List (ℕ × ℕ × ℕ)))}
    {wits : Array (Array (Array Wit))} (he : enumCheckF n levels wits = true)
    (hc : AllCheckedSym lib (finalStructs n levels)) : OrderCertified lib n :=
  ⟨levels, wits, by rwa [← enumCheckF_eq], hc⟩

/-- Order 0 needs no computation: the empty graph is colourable. -/
theorem combOrder_zero (lib : Array Obs) : CombOrder lib 0 := by
  intro G hR _ _
  apply hR.2.2
  refine ⟨fun _ => false, fun a b _ h => by simp at h, fun a b c ⟨h1, _, _⟩ => ?_⟩
  exact absurd (G.bound a b h1).1 (by omega)

theorem combOrder_of_certified {lib : Array Obs} {n : ℕ} (h : OrderCertified lib n) : CombOrder lib n := by
  obtain ⟨levels, wits, he, hc⟩ := h
  exact combOrder_of_sym (enumComplete_of he) hc

/-- **Main theorem.** If no library graph embeds in ℝ³ and every order `1 … N` is certified, then no KS
set in ℝ³ has at most `N` vectors. -/
theorem noKS_of_certified (N : ℕ) (lib : Array Obs) (hlib : ∀ H ∈ lib.toList, ¬ WeakEmb H)
    (hcert : ∀ n, 1 ≤ n → n ≤ N → OrderCertified lib n) : NoKSUpTo N :=
  noKS_of_comb N lib hlib fun n hn => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact combOrder_zero lib
    · exact combOrder_of_certified (hcert n hpos hn)

/-- With an empty obstruction library nothing about embeddings has to be certified. -/
theorem noKS_of_certified_nolib (N : ℕ) (hcert : ∀ n, 1 ≤ n → n ≤ N → OrderCertified #[] n) : NoKSUpTo N :=
  noKS_of_certified N #[] (fun H hH => by simp at hH) hcert

/-- **Fully certified form.** Every library graph carries an accepted obstruction certificate
(`skycheck obs`) and every order `1 … N` is certified (`skycheck enum` + `skycheck order`). -/
theorem noKS_of_all_certified (N : ℕ) (lib : Array Obs)
    (hlib : ∀ H ∈ lib.toList, ∃ c, obsCheck H c = true)
    (hcert : ∀ n, 1 ≤ n → n ≤ N → OrderCertified lib n) : NoKSUpTo N :=
  noKS_of_certified N lib (lib_sound hlib) hcert

end SkyLadder
