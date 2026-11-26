import SkyLadder.Encode
import Mathlib.Tactic

namespace SkyLadder
open Std.Sat Std.Tactic.BVDecide

/-! ### Soundness -/

section Sound
variable {S : Struc} {G : Gr S.n}

theorem triMatch_mem {t : Nat × Nat × Nat} {a b c : Nat} (h : triMatch t a b c = true) :
    memT t a = true ∧ memT t b = true ∧ memT t c = true := by
  obtain ⟨x, y, z⟩ := t
  simp only [triMatch, memT, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
    ⟨⟨h1, h2⟩, h3⟩ <;> subst h1 h2 h3 <;> simp

theorem tri_of_base {x y z : Nat} (hT : TriSetEq G S) (h : (x, y, z) ∈ S.bases) : IsTri G x y z := by
  apply (hT x y z).2
  unfold isBase
  rw [List.any_eq_true]
  exact ⟨(x, y, z), h, by simp [triMatch]⟩

/-- Pairs inside a base are edges of `G`. -/
theorem adj_of_basePair (hT : TriSetEq G S) {a b : Nat} (h : basePair S a b = true) : G.adj a b = true := by
  unfold basePair at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at h
  obtain ⟨hab, ⟨x, y, z⟩, hmem, ha, hb⟩ := h
  have ht := tri_of_base hT hmem
  obtain ⟨hxy, hyz, hxz⟩ := ht
  simp only [memT, Bool.or_eq_true, beq_iff_eq] at ha hb
  rcases ha with (rfl | rfl) | rfl <;> rcases hb with (rfl | rfl) | rfl <;>
    first | exact absurd rfl hab | assumption | (rw [G.symm]; assumption)

theorem negClause_sound (hT : TriSetEq G S) (P : List (Nat × Nat))
    (hP : ∀ p ∈ P, p.1 < S.n ∧ p.2 < S.n) (hnot : ∃ p ∈ P, G.adj p.1 p.2 = false) :
    (negClause S P).eval (alpha G) = true := by
  obtain ⟨p, hp, hadj⟩ := hnot
  unfold negClause CNF.Clause.eval
  rw [List.any_eq_true]
  refine ⟨(pvar S.n p.1 p.2, false), ?_, ?_⟩
  · apply List.mem_map_of_mem
    rw [List.mem_filter]
    refine ⟨hp, ?_⟩
    cases hb : basePair S p.1 p.2
    · rfl
    · rw [adj_of_basePair hT hb] at hadj; exact absurd hadj (by decide)
  · obtain ⟨h1, h2⟩ := hP p hp
    simp [alpha_pvar G h1 h2, hadj]

theorem posClause_sound (P : List (Nat × Nat)) (hP : ∀ p ∈ P, p.1 < S.n ∧ p.2 < S.n)
    (hyes : ∃ p ∈ P, G.adj p.1 p.2 = true ∧ basePair S p.1 p.2 = false) :
    (posClause S P).eval (alpha G) = true := by
  obtain ⟨p, hp, hadj, hb⟩ := hyes
  unfold posClause CNF.Clause.eval
  rw [List.any_eq_true]
  refine ⟨(pvar S.n p.1 p.2, true), ?_, ?_⟩
  · exact List.mem_map_of_mem (List.mem_filter.2 ⟨hp, by simp [hb]⟩)
  · obtain ⟨h1, h2⟩ := hP p hp
    simp [alpha_pvar G h1 h2, hadj]

theorem allLt_iff {n : Nat} {l : List Nat} : allLt n l = true ↔ ∀ a ∈ l, a < n := by
  simp [allLt]

theorem mem_pairsOf {T : List Nat} {p : Nat × Nat} : p ∈ pairsOf T ↔ p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 := by
  obtain ⟨a, b⟩ := p
  simp [pairsOf, List.mem_flatMap, List.mem_map, List.mem_filter, and_assoc]

theorem memT_cases {t : Nat × Nat × Nat} {a : Nat} (h : memT t a = true) : a = t.1 ∨ a = t.2.1 ∨ a = t.2.2 := by
  simp only [memT, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h <;> simp [h]

/-- Two distinct vertices of a triple both in `T` force at least two hits. -/
theorem hits_ge_two {T : List Nat} {t : Nat × Nat × Nat} {a b : Nat} (hab : a ≠ b)
    (ha : memT t a = true) (hb : memT t b = true) (haT : a ∈ T) (hbT : b ∈ T) : 2 ≤ hits T t := by
  obtain ⟨x, y, z⟩ := t
  have hca : T.contains a = true := List.contains_iff_mem.2 haT
  have hcb : T.contains b = true := List.contains_iff_mem.2 hbT
  rcases memT_cases ha with rfl | rfl | rfl <;> rcases memT_cases hb with h | h | h <;>
    simp only at h <;> subst h <;> first | exact absurd rfl hab | (simp only [hits]; simp [haT, hbT] <;> split <;> omega)

/-- One hit means some vertex of the triple lies in `T`. -/
theorem hit_of_one {T : List Nat} {t : Nat × Nat × Nat} (h : hits T t = 1) :
    t.1 ∈ T ∨ t.2.1 ∈ T ∨ t.2.2 ∈ T := by
  unfold hits at h
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨h1, h2, h3⟩ := hno
  simp [h1, h2, h3] at h

theorem triMatch_cover {t : Nat × Nat × Nat} {a b c : Nat} (h : triMatch t a b c = true) :
    (t.1 = a ∨ t.1 = b ∨ t.1 = c) ∧ (t.2.1 = a ∨ t.2.1 = b ∨ t.2.1 = c) ∧ (t.2.2 = a ∨ t.2.2 = b ∨ t.2.2 = c) := by
  obtain ⟨x, y, z⟩ := t
  simp only [triMatch, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
    ⟨⟨h1, h2⟩, h3⟩ <;> subst h1 h2 h3 <;> simp

/-- Every item whose guard passes yields a clause satisfied by the assignment of any reduced,
obstruction-free graph whose triangles are exactly the bases of `S`. -/
theorem clause_sound {lib : Array Obs} (hR : Reduced G) (hT : TriSetEq G S) (hO : ObsFree G lib)
    (it : Item) (hg : guard S lib it = true) : (clause S lib it).eval (alpha G) = true := by
  obtain ⟨hsq, hdeg, hncol⟩ := hR
  cases it with
  | tri a b c =>
    simp only [guard, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hg
    obtain ⟨⟨⟨⟨hlt, hab⟩, hbc⟩, hac⟩, hnb⟩ := hg
    rw [allLt_iff] at hlt
    apply negClause_sound hT
    · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [hlt]
    · by_contra hall
      push_neg at hall
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, ne_eq,
        Bool.not_eq_false] at hall
      obtain ⟨h1, h2, h3⟩ := hall
      have := (hT a b c).1 ⟨h1, h2, h3⟩
      rw [this] at hnb; exact absurd hnb (by decide)
  | cyc w x y z =>
    simp only [guard, Bool.and_eq_true, bne_iff_ne, ne_eq] at hg
    obtain ⟨⟨⟨⟨⟨⟨hlt, hwy⟩, hxz⟩, -⟩, -⟩, -⟩, -⟩ := hg
    rw [allLt_iff] at hlt
    apply negClause_sound hT
    · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [hlt]
    · by_contra hall
      push_neg at hall
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, ne_eq,
        Bool.not_eq_false] at hall
      obtain ⟨h1, h2, h3, h4⟩ := hall
      exact hsq w x y z hwy hxz h1 h2 h3 h4
  | deg v =>
    simp only [guard, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hv, hcnt⟩ := hg
    apply posClause_sound
    · intro p hp; simp only [List.mem_map, List.mem_filter, List.mem_range] at hp
      obtain ⟨u, ⟨hu, -⟩, rfl⟩ := hp; exact ⟨hv, hu⟩
    · -- v has ≥ 3 neighbours but < 3 base partners, so some neighbour is not a base partner
      by_contra hno
      push_neg at hno
      have h3 := hdeg v hv
      unfold nbrCount at h3
      have hsub : ((List.range S.n).filter (G.adj v)).length ≤ ((List.range S.n).filter (basePair S v)).length := by
        apply List.Sublist.length_le
        apply List.monotone_filter_right
        intro u hu
        have hun : u < S.n := (G.bound v u hu).2
        have hvu : u ≠ v := by intro e; subst e; rw [G.irrefl] at hu; exact absurd hu (by decide)
        have := hno (v, u) (List.mem_map.2 ⟨u, List.mem_filter.2 ⟨List.mem_range.2 hun, by simpa using hvu⟩, rfl⟩) hu
        simpa using this
      omega
  | trans T =>
    simp only [guard, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hg
    obtain ⟨hlt, hone⟩ := hg
    rw [allLt_iff] at hlt
    apply posClause_sound
    · intro p hp; rw [mem_pairsOf] at hp; exact ⟨hlt _ hp.1, hlt _ hp.2.1⟩
    · by_contra hno
      push_neg at hno
      apply hncol
      refine ⟨fun u => T.contains u, ?_, ?_⟩
      · intro a b hab ⟨ha, hb⟩
        have haT := List.contains_iff_mem.1 ha
        have hbT := List.contains_iff_mem.1 hb
        have hne : a ≠ b := by intro e; subst e; rw [G.irrefl] at hab; exact absurd hab (by decide)
        have hbp := hno (a, b) (mem_pairsOf.2 ⟨haT, hbT, hne⟩) hab
        simp only [ne_eq, Bool.not_eq_false] at hbp
        unfold basePair at hbp
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at hbp
        obtain ⟨-, t, ht, hat, hbt⟩ := hbp
        have := hits_ge_two hne hat hbt haT hbT
        rw [hone t ht] at this; omega
      · intro a b c htri
        have hb := (hT a b c).1 htri
        unfold isBase at hb
        rw [List.any_eq_true] at hb
        obtain ⟨t, ht, hm⟩ := hb
        obtain ⟨c1, c2, c3⟩ := triMatch_cover hm
        rcases hit_of_one (hone t ht) with h | h | h
        · rcases c1 with e | e | e <;> rw [e] at h <;> simp [h]
        · rcases c2 with e | e | e <;> rw [e] at h <;> simp [h]
        · rcases c3 with e | e | e <;> rw [e] at h <;> simp [h]
  | obs i f =>
    simp only [guard] at hg
    split at hg
    · rename_i hi
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hg
      obtain ⟨⟨⟨hlen, hlt⟩, hnd⟩, hedge⟩ := hg
      rw [allLt_iff] at hlt
      have hget : lib[i]! = lib[i] := by simp [hi]
      simp only [clause, hi, if_true, hget]
      have hfl : ∀ j, j < lib[i].m → fget f j < S.n := by
        intro j hj
        have : j < f.length := by omega
        unfold fget; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
        exact hlt _ (List.getElem_mem this)
      apply negClause_sound hT
      · intro p hp
        simp only [mapEdges, List.mem_map] at hp
        obtain ⟨e, he, rfl⟩ := hp
        have := hedge e he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨hfl _ this.1, hfl _ this.2⟩
      · by_contra hall
        push_neg at hall
        apply hO lib[i] (Array.getElem_mem_toList hi)
        refine ⟨fget f, ?_, hfl, ?_⟩
        · intro a b ha hb hab
          have ha' : a < f.length := by omega
          have hb' : b < f.length := by omega
          unfold fget at hab
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha', Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some] at hab
          exact (List.Nodup.getElem_inj_iff hnd).1 hab
        · intro e he
          have := hall (fget f e.1, fget f e.2) (List.mem_map.2 ⟨e, he, rfl⟩)
          simpa using this
    · exact absurd hg (by decide)

/-- **Per-structure soundness.** If `check` accepts, then no reduced, obstruction-free graph has
exactly the bases of `S` as its triangles. -/
theorem check_sound {lib : Array Obs} {items : List Item} {proof : Array LRAT.IntAction}
    (h : check S lib items proof = true) (G : Gr S.n) (hR : Reduced G) (hT : TriSetEq G S)
    (hO : ObsFree G lib) : False := by
  unfold check at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hg, hl⟩ := h
  have hsat : (structCNF S lib items).eval (alpha G) = true := by
    unfold structCNF CNF.eval
    rw [List.all_map, List.all_eq_true]
    intro it hit
    exact clause_sound hR hT hO it (List.all_eq_true.1 hg it hit)
  rw [Bool.or_eq_true] at hl
  rcases hl with he | hl
  · -- an empty clause is false under every assignment
    rw [List.any_eq_true] at he
    obtain ⟨c, hc, hce⟩ := he
    unfold CNF.eval at hsat
    have := List.all_eq_true.1 hsat c hc
    rw [List.isEmpty_iff] at hce
    subst hce
    simp [CNF.Clause.eval] at this
  · have hun := LRAT.check_sound proof _ hl
    rw [hun (alpha G)] at hsat
    exact absurd hsat (by decide)

end Sound
end SkyLadder
