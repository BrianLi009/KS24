/-
Soundness of lex-leader symmetry breaking.

Every certified generator `σ` (with inverse `τ`) is an automorphism of the structure, so relabelling a
counterexample by `σ` gives another counterexample. Among all graphs reachable from a counterexample
this way, take one whose edge vector (along `pairList`) is lexicographically largest; it satisfies
`x ≥lex σ(x)` for every generator, hence every lex-leader clause.
-/
import SkyLadder.Combine
import Mathlib.Tactic

namespace SkyLadder
open Std.Sat Std.Tactic.BVDecide

/-! ### `isBase` is symmetric and transported by structure maps -/

theorem triMatch_swap12 (t : ℕ × ℕ × ℕ) (a b c : ℕ) : triMatch t a b c = triMatch t b a c := by
  simp only [triMatch]; cases (t.1 == a) <;> cases (t.1 == b) <;> cases (t.1 == c) <;>
    cases (t.2.1 == a) <;> cases (t.2.1 == b) <;> cases (t.2.1 == c) <;>
    cases (t.2.2 == a) <;> cases (t.2.2 == b) <;> cases (t.2.2 == c) <;> rfl

theorem triMatch_swap23 (t : ℕ × ℕ × ℕ) (a b c : ℕ) : triMatch t a b c = triMatch t a c b := by
  simp only [triMatch]; cases (t.1 == a) <;> cases (t.1 == b) <;> cases (t.1 == c) <;>
    cases (t.2.1 == a) <;> cases (t.2.1 == b) <;> cases (t.2.1 == c) <;>
    cases (t.2.2 == a) <;> cases (t.2.2 == b) <;> cases (t.2.2 == c) <;> rfl

theorem isBase_swap12 (S : Struc) (a b c : ℕ) : isBase S a b c = isBase S b a c := by
  unfold isBase; congr 1; funext t; exact triMatch_swap12 t a b c

theorem isBase_swap23 (S : Struc) (a b c : ℕ) : isBase S a b c = isBase S a c b := by
  unfold isBase; congr 1; funext t; exact triMatch_swap23 t a b c

theorem isBase_map (S : Struc) (f : ℕ → ℕ)
    (hf : ∀ t ∈ S.bases, isBase S (f t.1) (f t.2.1) (f t.2.2) = true) {x y z : ℕ}
    (h : isBase S x y z = true) : isBase S (f x) (f y) (f z) = true := by
  unfold isBase at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨u, v, w⟩, ht, hm⟩ := h
  have := hf _ ht
  simp only [triMatch, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp only at this
  · exact this
  · rwa [isBase_swap23]
  · rwa [isBase_swap12]
  · rwa [isBase_swap12, isBase_swap23]
  · rwa [isBase_swap23, isBase_swap12]
  · rwa [isBase_swap23, isBase_swap12, isBase_swap23]

/-! ### Certified generators as relabellings -/

def sgetD (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

theorem symGuard_spec {S : Struc} {st : List ℕ × List ℕ} (h : symGuard S st = true) :
    (∀ i, i < S.n → sgetD st.1 i < S.n) ∧ (∀ i, i < S.n → sgetD st.2 i < S.n) ∧
    (∀ i, i < S.n → sgetD st.2 (sgetD st.1 i) = i) ∧ (∀ i, i < S.n → sgetD st.1 (sgetD st.2 i) = i) ∧
    (∀ t ∈ S.bases, isBase S (sgetD st.1 t.1) (sgetD st.1 t.2.1) (sgetD st.1 t.2.2) = true) ∧
    (∀ t ∈ S.bases, isBase S (sgetD st.2 t.1) (sgetD st.2 t.2.1) (sgetD st.2 t.2.2) = true) := by
  simp only [symGuard, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have get : ∀ (l : List ℕ), l.length = S.n → (∀ a ∈ l, a < S.n) → ∀ i, i < S.n → sgetD l i < S.n := by
    intro l hl hlt i hi; unfold sgetD
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hlt _ (List.getElem_mem _)
  exact ⟨get _ h1 (allLt_iff.1 h3), get _ h2 (allLt_iff.1 h4), fun i hi => (h5 i hi).1, fun i hi => (h5 i hi).2, h6, h7⟩


def symRelab {S : Struc} (st : List ℕ × List ℕ) (h : symGuard S st = true) : Relab S.n where
  q := sgetD st.1
  p := sgetD st.2
  hq := (symGuard_spec h).1
  hp := (symGuard_spec h).2.1
  pq := (symGuard_spec h).2.2.1
  qp := (symGuard_spec h).2.2.2.1

theorem triSetEq_sym {S : Struc} {st : List ℕ × List ℕ} (h : symGuard S st = true) {G : Gr S.n}
    (hT : TriSetEq G S) : TriSetEq (relabel G (symRelab st h)) S := by
  obtain ⟨hq, hp, hpq, hqp, hσ, hτ⟩ := symGuard_spec h
  intro a b c
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [relabel_adj] at h1 h2 h3
    have hb := (hT _ _ _).1 ⟨h1.2.2, h2.2.2, h3.2.2⟩
    have := isBase_map S (sgetD st.2) hτ hb
    simp only [symRelab] at this
    rwa [hpq a h1.1, hpq b h1.2.1, hpq c h2.2.1] at this
  · intro hb
    obtain ⟨t1, t2, t3⟩ := (hT a b c).2 hb
    have ha := (G.bound a b t1).1
    have hb' := (G.bound a b t1).2
    have hc := (G.bound b c t2).2
    have hσb := isBase_map S (sgetD st.1) hσ hb
    obtain ⟨u1, u2, u3⟩ := (hT _ _ _).2 hσb
    refine ⟨relabel_adj.2 ⟨ha, hb', u1⟩, relabel_adj.2 ⟨hb', hc, u2⟩, relabel_adj.2 ⟨ha, hc, u3⟩⟩

/-! ### Reachable graphs -/

inductive Reach {S : Struc} (syms : List (List ℕ × List ℕ)) (G : Gr S.n) : Gr S.n → Prop
  | refl : Reach syms G G
  | step {H : Gr S.n} (st : List ℕ × List ℕ) (hst : st ∈ syms) (hg : symGuard S st = true) :
      Reach syms G H → Reach syms G (relabel H (symRelab st hg))

theorem Reach.preserve {S : Struc} {syms : List (List ℕ × List ℕ)} {lib : Array Obs} {G H : Gr S.n}
    (hr : Reach syms G H) (hR : Reduced G) (hT : TriSetEq G S) (hO : ObsFree G lib) :
    Reduced H ∧ TriSetEq H S ∧ ObsFree H lib := by
  induction hr with
  | refl => exact ⟨hR, hT, hO⟩
  | step st _ hg _ ih =>
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := ih
    exact ⟨⟨relabel_squarefree _ h1, relabel_minDeg _ h2, relabel_not_colourable _ h3⟩,
      triSetEq_sym hg h4, relabel_obsFree _ h5⟩

/-! ### Lexicographic order through a binary key -/

def keyN : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 2 ^ t.length else 0) + keyN t

theorem keyN_lt (l : List Bool) : keyN l < 2 ^ l.length := by
  induction l with
  | nil => simp [keyN]
  | cons b t ih => simp only [keyN, List.length_cons, pow_succ]; split <;> omega

theorem lex_of_keyN : ∀ (l1 l2 : List Bool), l1.length = l2.length → keyN l2 ≤ keyN l1 →
    ∀ i (hi : i < l1.length) (hi2 : i < l2.length), (∀ j (hj : j < i), l1[j]'(by omega) = l2[j]'(by omega)) →
      l2[i] = true → l1[i] = true
  | [], _, _, _, i, hi, _, _, _ => absurd hi (by simp)
  | _ :: _, [], hl, _, _, _, _, _, _ => absurd hl (by simp)
  | b1 :: t1, b2 :: t2, hl, hk, i, hi, hi2, hpre, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at h2 ⊢
      by_contra hb1
      simp only [Bool.not_eq_true] at hb1
      have hlt := keyN_lt t1
      rw [hl] at hlt
      simp only [keyN, h2, hb1, if_true, Bool.false_eq_true, if_false] at hk
      omega
    | succ k =>
      simp only [List.getElem_cons_succ] at h2 ⊢
      have e0 := hpre 0 (by omega)
      simp only [List.getElem_cons_zero] at e0
      subst e0
      have hk' : keyN t2 ≤ keyN t1 := by simp only [keyN, hl] at hk; omega
      exact lex_of_keyN t1 t2 hl hk' k (by simpa using hi) (by simpa using hi2)
        (fun j hj => by simpa using hpre (j + 1) (by omega)) h2


/-! ### The lex-maximal reachable graph -/

def keyL (S : Struc) (H : Gr S.n) : List Bool := (pairList S).map (fun p => H.adj p.1 p.2)

theorem exists_max_reach {S : Struc} (syms : List (List ℕ × List ℕ)) (G : Gr S.n) :
    ∃ H, Reach syms G H ∧ ∀ H', Reach syms G H' → keyN (keyL S H') ≤ keyN (keyL S H) := by
  let K : Set ℕ := {k | ∃ H, Reach syms G H ∧ keyN (keyL S H) = k}
  have hfin : K.Finite := by
    apply (Set.finite_Iio (2 ^ (pairList S).length)).subset
    rintro k ⟨H, -, rfl⟩
    have := keyN_lt (keyL S H)
    simp only [keyL, List.length_map] at this
    exact this
  obtain ⟨k, ⟨H, hH, rfl⟩, hmax⟩ := Set.exists_max_image K id hfin ⟨_, G, Reach.refl, rfl⟩
  exact ⟨H, hH, fun H' hH' => hmax _ ⟨H', hH', rfl⟩⟩

theorem mem_pairList {S : Struc} {p : ℕ × ℕ} (h : p ∈ pairList S) : p.1 < p.2 ∧ p.2 < S.n := by
  simp only [pairList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨a, ha, b, ⟨hb, hab, -⟩, rfl⟩ := h
  exact ⟨hab, hb⟩

theorem pairList_length_le (S : Struc) : (pairList S).length ≤ S.n * S.n := by
  unfold pairList
  rw [List.length_flatMap]
  calc ((List.range S.n).map fun a => (((List.range S.n).filter _).map _).length).sum
      ≤ ((List.range S.n).map fun _ => S.n).sum := by
        apply List.sum_le_sum; intro a _
        simp only [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
    _ = S.n * S.n := by simp [List.sum_replicate, List.map_const']

/-- Position `j` agrees in `H` and in its relabelling by `σ`. -/
def agree {S : Struc} (H : Gr S.n) (σ : List ℕ) (j : ℕ) : Prop :=
  ∀ hj : j < (pairList S).length, H.adj ((pairList S)[j]).1 ((pairList S)[j]).2 =
    H.adj (sgetD σ ((pairList S)[j]).1) (sgetD σ ((pairList S)[j]).2)

theorem lexGe_of_max {S : Struc} {syms : List (List ℕ × List ℕ)} {G H : Gr S.n} (hH : Reach syms G H)
    (hmax : ∀ H', Reach syms G H' → keyN (keyL S H') ≤ keyN (keyL S H))
    {st : List ℕ × List ℕ} (hst : st ∈ syms) (hg : symGuard S st = true)
    (i : ℕ) (hi : i < (pairList S).length) (hpre : ∀ j, j < i → agree H st.1 j)
    (hy : H.adj (sgetD st.1 ((pairList S)[i]).1) (sgetD st.1 ((pairList S)[i]).2) = true) :
    H.adj ((pairList S)[i]).1 ((pairList S)[i]).2 = true := by
  have hle := hmax _ (Reach.step st hst hg hH)
  have hrel : ∀ j (hj : j < (pairList S).length), (keyL S (relabel H (symRelab st hg)))[j]'(by simpa [keyL] using hj) =
      H.adj (sgetD st.1 ((pairList S)[j]).1) (sgetD st.1 ((pairList S)[j]).2) := by
    intro j hj
    have hm := mem_pairList (List.getElem_mem hj)
    simp only [keyL, List.getElem_map]
    have h1 : ((pairList S)[j]).1 < S.n := by omega
    rw [show (relabel H (symRelab st hg)).adj _ _ = _ from rfl]
    simp [relabel, h1, hm.2, symRelab]
  have := lex_of_keyN (keyL S H) (keyL S (relabel H (symRelab st hg))) (by simp [keyL]) hle i
    (by simpa [keyL] using hi) (by simpa [keyL] using hi)
    (fun j hj => by rw [hrel j (by omega)]; simpa [keyL] using hpre j hj (by omega))
    (by rw [hrel i hi]; exact hy)
  simpa [keyL] using this


/-! ### The satisfying assignment -/

theorem pvar_lt {n a b : ℕ} (ha : a < n) (hb : b < n) : pvar n a b < n * n := by
  unfold pvar
  split
  · calc n * a + b < n * a + n := by omega
      _ = n * (a + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left _ (by omega)
  · calc n * b + a < n * b + n := by omega
      _ = n * (b + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left _ (by omega)

open Classical

noncomputable def beta (S : Struc) (syms : List (List ℕ × List ℕ)) (H : Gr S.n) : ℕ → Bool := fun v =>
  if v < S.n * S.n then alpha H v else
    match syms[v / (S.n * S.n) - 1]? with
    | some st => decide (∀ j, j ≤ v % (S.n * S.n) → agree H st.1 j)
    | none => false

theorem beta_pair {S : Struc} {syms : List (List ℕ × List ℕ)} {H : Gr S.n} {a b : ℕ} (ha : a < S.n)
    (hb : b < S.n) : beta S syms H (pvar S.n a b) = H.adj a b := by
  unfold beta; rw [if_pos (pvar_lt ha hb), alpha_pvar H ha hb]

theorem beta_aux {S : Struc} {syms : List (List ℕ × List ℕ)} {H : Gr S.n} {k i : ℕ} {st : List ℕ × List ℕ}
    (hk : syms[k]? = some st) (hi : i < S.n * S.n) :
    beta S syms H (auxVar S.n k i) = decide (∀ j, j ≤ i → agree H st.1 j) := by
  have hpos : 0 < S.n * S.n := by omega
  unfold beta auxVar
  have h1 : ¬ (S.n * S.n * (k + 1) + i < S.n * S.n) := by
    have : S.n * S.n ≤ S.n * S.n * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [if_neg h1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.add_sub_cancel,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hi, hk]

theorem eval_append {β : ℕ → Bool} (c d : CNF.Clause ℕ) :
    CNF.Clause.eval β (c ++ d) = (CNF.Clause.eval β c || CNF.Clause.eval β d) := by
  simp [CNF.Clause.eval, List.any_append]

theorem chain_sat {S : Struc} {syms : List (List ℕ × List ℕ)} {G H : Gr S.n} (hH : Reach syms G H)
    (hmax : ∀ H', Reach syms G H' → keyN (keyL S H') ≤ keyN (keyL S H))
    {st : List ℕ × List ℕ} (hst : st ∈ syms) (hg : symGuard S st = true) {k : ℕ} (hk : syms[k]? = some st) :
    ∀ (rest : List (ℕ × ℕ)) (i : ℕ), (pairList S).drop i = rest →
      ∀ c ∈ lexChain S.n k st.1 i rest, CNF.Clause.eval (beta S syms H) c = true := by
  obtain ⟨hq, -, -, -, -, -⟩ := symGuard_spec hg
  have hm := pairList_length_le S
  intro rest
  induction rest with
  | nil => intro i _ c hc; simp [lexChain] at hc
  | cons ab rest ih =>
    intro i hdrop c hc
    obtain ⟨a, b⟩ := ab
    have hi : i < (pairList S).length := by
      by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hdrop; simp at hdrop
    rw [List.drop_eq_getElem_cons hi] at hdrop
    simp only [List.cons.injEq] at hdrop
    obtain ⟨hPi, hrest⟩ := hdrop
    have hab := mem_pairList (List.getElem_mem hi)
    rw [hPi] at hab
    simp only at hab
    have ha : a < S.n := by omega
    have hb : b < S.n := hab.2
    have hσa := hq a ha
    have hσb := hq b hb
    -- prefix information
    have hpre : (i = 0 ∨ beta S syms H (auxVar S.n k (i - 1)) = true) → ∀ j, j < i → agree H st.1 j := by
      rintro (h0 | h1) j hj
      · omega
      · rw [beta_aux hk (by omega)] at h1
        exact (of_decide_eq_true h1) j (by omega)
    have agree_i : H.adj a b = H.adj (sgetD st.1 a) (sgetD st.1 b) → agree H st.1 i := by
      intro e _; simp only [hPi]; exact e
    have pe_i : (∀ j, j < i → agree H st.1 j) → agree H st.1 i →
        beta S syms H (auxVar S.n k i) = true := by
      intro hlt hai
      rw [beta_aux hk (by omega)]
      apply decide_eq_true
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with h | rfl
      · exact hlt j h
      · exact hai
    have lexi : (∀ j, j < i → agree H st.1 j) → H.adj (sgetD st.1 a) (sgetD st.1 b) = true → H.adj a b = true := by
      intro hlt hy
      have := lexGe_of_max hH hmax hst hg i hi hlt (by simp only [hPi]; exact hy)
      simpa [hPi] using this
    unfold lexChain at hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    swap
    · exact ih (i + 1) hrest c hc
    -- the clauses at position i
    set prev : CNF.Clause ℕ := if i = 0 then [] else [(auxVar S.n k (i - 1), false)] with hprev
    have hprevcase : CNF.Clause.eval (beta S syms H) prev = true ∨ ∀ j, j < i → agree H st.1 j := by
      by_cases h0 : i = 0
      · right; exact hpre (Or.inl h0)
      · cases hb' : beta S syms H (auxVar S.n k (i - 1))
        · left; simp [hprev, h0, CNF.Clause.eval, hb']
        · right; exact hpre (Or.inr hb')
    have bx := beta_pair (syms := syms) (H := H) ha hb
    have byy := beta_pair (syms := syms) (H := H) hσa hσb
    split at hc
    · rename_i hxy
      simp only [List.mem_singleton] at hc; subst hc
      rw [eval_append]
      rcases hprevcase with h | h
      · simp [h]
      · have : H.adj a b = H.adj (sgetD st.1 a) (sgetD st.1 b) := by
          rw [← bx, ← byy]; unfold sgetD; rw [hxy]
        simp [CNF.Clause.eval, pe_i h (agree_i this)]
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hprevcase with h | h
      · rcases hc with rfl | rfl | rfl <;> rw [eval_append] <;> simp [h]
      · rcases hc with rfl | rfl | rfl <;> rw [eval_append] <;>
          simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] <;>
          right <;> unfold sgetD at lexi agree_i byy <;> simp only [bx, byy, beq_iff_eq]
        · cases hY : H.adj (st.1.getD a 0) (st.1.getD b 0)
          · simp
          · simp [lexi h hY]
        · cases hX : H.adj a b <;> cases hY : H.adj (st.1.getD a 0) (st.1.getD b 0) <;> simp
          exact pe_i h (agree_i (by rw [hX, hY]))
        · cases hX : H.adj a b <;> cases hY : H.adj (st.1.getD a 0) (st.1.getD b 0) <;> simp
          exact pe_i h (agree_i (by rw [hX, hY]))


/-! ### Soundness of the checker with symmetry breaking -/

theorem clause_lits_lt {S : Struc} {lib : Array Obs} {it : Item} (hg : guard S lib it = true) :
    ∀ l ∈ clause S lib it, l.1 < S.n * S.n := by
  have neg : ∀ P : List (ℕ × ℕ), (∀ p ∈ P, p.1 < S.n ∧ p.2 < S.n) → ∀ l ∈ negClause S P, l.1 < S.n * S.n := by
    intro P hP l hl
    simp only [negClause, List.mem_map, List.mem_filter] at hl
    obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hl
    exact pvar_lt (hP p hp).1 (hP p hp).2
  have pos : ∀ P : List (ℕ × ℕ), (∀ p ∈ P, p.1 < S.n ∧ p.2 < S.n) → ∀ l ∈ posClause S P, l.1 < S.n * S.n := by
    intro P hP l hl
    simp only [posClause, List.mem_map, List.mem_filter] at hl
    obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hl
    exact pvar_lt (hP p hp).1 (hP p hp).2
  cases it with
  | tri a b c =>
    simp only [guard, Bool.and_eq_true] at hg
    have h := allLt_iff.1 hg.1.1.1.1
    apply neg; intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [h]
  | cyc w x y z =>
    simp only [guard, Bool.and_eq_true] at hg
    have h := allLt_iff.1 hg.1.1.1.1.1.1
    apply neg; intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [h]
  | deg v =>
    simp only [guard, Bool.and_eq_true, decide_eq_true_eq] at hg
    apply pos; intro p hp
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hp
    obtain ⟨u, ⟨hu, -⟩, rfl⟩ := hp; exact ⟨hg.1, hu⟩
  | trans T =>
    simp only [guard, Bool.and_eq_true] at hg
    have h := allLt_iff.1 hg.1
    apply pos; intro p hp; rw [mem_pairsOf] at hp; exact ⟨h _ hp.1, h _ hp.2.1⟩
  | obs i f =>
    simp only [guard] at hg
    split at hg
    · rename_i hi
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hg
      obtain ⟨⟨⟨hlen, hlt⟩, -⟩, hedge⟩ := hg
      rw [allLt_iff] at hlt
      have hget : lib[i]! = lib[i] := by simp [hi]
      simp only [clause, hi, if_true, hget]
      apply neg
      intro p hp
      simp only [mapEdges, List.mem_map] at hp
      obtain ⟨e, he, rfl⟩ := hp
      have := hedge e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      have fl : ∀ j, j < lib[i].m → fget f j < S.n := by
        intro j hj
        have : j < f.length := by omega
        unfold fget; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
        exact hlt _ (List.getElem_mem this)
      exact ⟨fl _ this.1, fl _ this.2⟩
    · exact absurd hg (by decide)

theorem eval_congr {β β' : ℕ → Bool} {c : CNF.Clause ℕ} (h : ∀ l ∈ c, β l.1 = β' l.1) :
    CNF.Clause.eval β c = CNF.Clause.eval β' c := by
  unfold CNF.Clause.eval
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [List.any_cons]
    rw [h l (by simp), ih (fun l' hl' => h l' (by simp [hl']))]

/-- Under the guards, a reduced obstruction-free graph with the structure's triangles gives an
assignment satisfying the full CNF (encoding plus lex-leader clauses). -/
theorem fullCNF_sat {S : Struc} {lib : Array Obs} {items : List Item} {syms : List (List ℕ × List ℕ)}
    (hg : items.all (guard S lib) = true) (hs : syms.all (symGuard S) = true) (G : Gr S.n)
    (hR : Reduced G) (hT : TriSetEq G S) (hO : ObsFree G lib) :
    ∃ β, (fullCNF S lib items syms).eval β = true := by
  obtain ⟨H, hreach, hmax⟩ := exists_max_reach syms G
  obtain ⟨hRH, hTH, hOH⟩ := hreach.preserve hR hT hO
  refine ⟨beta S syms H, ?_⟩
  unfold fullCNF CNF.eval
  rw [List.all_append, Bool.and_eq_true]
  constructor
  · unfold structCNF
    rw [List.all_map, List.all_eq_true]
    intro it hit
    have hgi := List.all_eq_true.1 hg it hit
    simp only [Function.comp]
    rw [eval_congr (β' := alpha H) (fun l hl => by
      unfold beta; rw [if_pos (clause_lits_lt hgi l hl)])]
    exact clause_sound hRH hTH hOH it hgi
  · rw [List.all_eq_true]
    intro c hc
    unfold lexCNF at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨⟨st, k⟩, hmem, hc⟩ := hc
    have hk : syms[k]? = some st := by
      rw [List.mem_zipIdx_iff_getElem?] at hmem; simpa using hmem
    have hst : st ∈ syms := List.mem_of_getElem? hk
    exact chain_sat hreach hmax hst (List.all_eq_true.1 hs st hst) hk (pairList S) 0 (by simp) c hc

/-- **Per-structure soundness with symmetry breaking.** -/
theorem checkSym_sound {S : Struc} {lib : Array Obs} {items : List Item} {syms : List (List ℕ × List ℕ)}
    {proof : Array LRAT.IntAction} (h : checkSym S lib items syms proof = true) (G : Gr S.n)
    (hR : Reduced G) (hT : TriSetEq G S) (hO : ObsFree G lib) : False := by
  unfold checkSym at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hg, hs⟩, hl⟩ := h
  obtain ⟨β, hsat⟩ := fullCNF_sat hg hs G hR hT hO
  rcases hl with he | hl
  · rw [List.any_eq_true] at he
    obtain ⟨c, hc, hce⟩ := he
    unfold CNF.eval at hsat
    have := List.all_eq_true.1 hsat c hc
    rw [List.isEmpty_iff] at hce
    subst hce
    simp [CNF.Clause.eval] at this
  · have hun := LRAT.check_sound proof _ hl
    rw [hun β] at hsat
    exact absurd hsat (by decide)

end SkyLadder

namespace SkyLadder

end SkyLadder
