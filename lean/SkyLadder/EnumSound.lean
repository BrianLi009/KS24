import SkyLadder.Enum
import Mathlib.Tactic

namespace SkyLadder
open Finset

/-! ### Basic semantics -/

theorem memT_iff {t : ℕ × ℕ × ℕ} {a : ℕ} : memT t a = true ↔ a ∈ tset t := by
  obtain ⟨x, y, z⟩ := t
  simp [memT, tset, or_assoc]

theorem mem_fam {l : List (ℕ × ℕ × ℕ)} {s : Finset ℕ} : s ∈ fam l ↔ ∃ t ∈ l, tset t = s := by
  simp [fam]

theorem colB_iff {l : List (ℕ × ℕ × ℕ)} {a b : ℕ} : colB l a b = true ↔ Col (fam l) a b := by
  simp only [colB, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, memT_iff, Col]
  constructor
  · rintro ⟨hab, t, ht, ha, hb⟩; exact ⟨hab, tset t, mem_fam.2 ⟨t, ht, rfl⟩, ha, hb⟩
  · rintro ⟨hab, s, hs, ha, hb⟩
    obtain ⟨t, ht, rfl⟩ := mem_fam.1 hs
    exact ⟨hab, t, ht, ha, hb⟩

theorem fam_cons (t : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) : fam (t :: l) = insert (tset t) (fam l) := by
  simp [fam]

theorem colB'_iff {l : List (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ} {a b : ℕ} :
    colB' l t a b = true ↔ Col (insert (tset t) (fam l)) a b := by
  unfold colB'; rw [colB_iff, fam_cons]

/-! ### Deleting a base keeps a family valid -/

theorem two_le_inter {s s' : Finset ℕ} {a b : ℕ} (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) (ha' : a ∈ s')
    (hb' : b ∈ s') : 2 ≤ (s ∩ s').card := by
  have : ({a, b} : Finset ℕ) ⊆ s ∩ s' := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp_all
  have h2 : ({a, b} : Finset ℕ).card = 2 := card_pair hab
  have := card_le_card this; omega

theorem Col.mono {B B' : Fam} (h : B ⊆ B') {a b : ℕ} (hc : Col B a b) : Col B' a b :=
  ⟨hc.1, by obtain ⟨_, t, ht, ha, hb⟩ := hc; exact ⟨t, h ht, ha, hb⟩⟩

theorem Valid.erase {n : ℕ} {B : Fam} (hV : Valid n B) (s : Finset ℕ) : Valid n (B.erase s) where
  card3 t ht := hV.card3 t (mem_of_mem_erase ht)
  lt t ht := hV.lt t (mem_of_mem_erase ht)
  linear t ht t' ht' h := hV.linear t (mem_of_mem_erase ht) t' (mem_of_mem_erase ht') h
  sqf a b c d h1 h2 c1 c2 c3 c4 :=
    hV.sqf a b c d h1 h2 (c1.mono (erase_subset _ _)) (c2.mono (erase_subset _ _))
      (c3.mono (erase_subset _ _)) (c4.mono (erase_subset _ _))
  closed a b c c1 c2 c3 := by
    have hin := hV.closed a b c (c1.mono (erase_subset _ _)) (c2.mono (erase_subset _ _)) (c3.mono (erase_subset _ _))
    refine mem_erase.2 ⟨?_, hin⟩
    rintro rfl
    obtain ⟨hab, t, ht, ha, hb⟩ := c1
    have hts : t ≠ {a, b, c} := ne_of_mem_erase ht
    have := hV.linear t (mem_of_mem_erase ht) _ hin hts
    have := two_le_inter (s := t) (s' := {a, b, c}) hab ha hb (by simp) (by simp)
    omega

/-! ### Relabelling a family -/

/-- Image of a family under a vertex map. -/
def famImage (p : ℕ → ℕ) (B : Fam) : Fam := B.image (fun t => t.image p)

theorem famImage_insert (p : ℕ → ℕ) (s : Finset ℕ) (B : Fam) :
    famImage p (insert s B) = insert (s.image p) (famImage p B) := by
  simp [famImage, image_insert]

theorem famImage_comp (p p' : ℕ → ℕ) (B : Fam) : famImage p' (famImage p B) = famImage (p' ∘ p) B := by
  simp [famImage, image_image, Function.comp_def]

/-- A map injective on `{0, …, n-1}` and into it. -/
structure InjOn' (n : ℕ) (p : ℕ → ℕ) : Prop where
  lt : ∀ x, x < n → p x < n
  inj : ∀ x y, x < n → y < n → p x = p y → x = y

theorem image_inter_of {n : ℕ} {p : ℕ → ℕ} (hp : InjOn' n p) {s t : Finset ℕ}
    (hs : ∀ x ∈ s, x < n) (ht : ∀ x ∈ t, x < n) : (s ∩ t).image p = s.image p ∩ t.image p := by
  ext y; simp only [mem_image, mem_inter]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨x, h1, rfl⟩, ⟨x, h2, rfl⟩⟩
  · rintro ⟨⟨x, h1, rfl⟩, ⟨x', h2, e⟩⟩
    have := hp.inj x' x (ht x' h2) (hs x h1) e; subst this; exact ⟨x', ⟨h1, h2⟩, rfl⟩

theorem card_image_of {n : ℕ} {p : ℕ → ℕ} (hp : InjOn' n p) {s : Finset ℕ} (hs : ∀ x ∈ s, x < n) :
    (s.image p).card = s.card :=
  card_image_of_injOn (fun x hx y hy e => hp.inj x y (hs x hx) (hs y hy) e)


theorem col_image {n : ℕ} {p : ℕ → ℕ} {B : Fam} (hlt : ∀ t ∈ B, ∀ x ∈ t, x < n) {a b : ℕ}
    (h : Col (famImage p B) a b) : ∃ a' b', a' < n ∧ b' < n ∧ p a' = a ∧ p b' = b ∧ ∃ s ∈ B, a' ∈ s ∧ b' ∈ s := by
  obtain ⟨_, t, ht, ha, hb⟩ := h
  simp only [famImage, mem_image] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  simp only [mem_image] at ha hb
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  exact ⟨a', b', hlt s hs a' ha', hlt s hs b' hb', rfl, rfl, s, hs, ha', hb'⟩

theorem col_image_iff {n : ℕ} {p : ℕ → ℕ} (hp : InjOn' n p) {B : Fam} (hlt : ∀ t ∈ B, ∀ x ∈ t, x < n)
    {x y : ℕ} (hx : x < n) (hy : y < n) : Col (famImage p B) (p x) (p y) ↔ Col B x y := by
  constructor
  · intro h
    obtain ⟨a', b', ha', hb', ea, eb, s, hs, h1, h2⟩ := col_image hlt h
    have e1 := hp.inj a' x ha' hx ea
    have e2 := hp.inj b' y hb' hy eb
    subst e1 e2
    exact ⟨fun e => h.1 (by rw [e]), s, hs, h1, h2⟩
  · rintro ⟨hxy, s, hs, h1, h2⟩
    refine ⟨fun e => hxy (hp.inj x y hx hy e), s.image p, mem_image.2 ⟨s, hs, rfl⟩,
      mem_image_of_mem p h1, mem_image_of_mem p h2⟩

theorem Valid.image {n : ℕ} {p : ℕ → ℕ} (hp : InjOn' n p) {B : Fam} (hV : Valid n B) :
    Valid n (famImage p B) where
  card3 t ht := by
    simp only [famImage, mem_image] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    rw [card_image_of hp (hV.lt s hs)]; exact hV.card3 s hs
  lt t ht x hx := by
    simp only [famImage, mem_image] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    simp only [mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hp.lt y (hV.lt s hs y hy)
  linear t ht t' ht' hne := by
    simp only [famImage, mem_image] at ht ht'
    obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨s', hs', rfl⟩ := ht'
    have hss : s ≠ s' := fun e => hne (by rw [e])
    rw [← image_inter_of hp (hV.lt s hs) (hV.lt s' hs')]
    exact (card_image_le).trans (hV.linear s hs s' hs' hss)
  sqf a b c d hac hbd c1 c2 c3 c4 := by
    obtain ⟨a', b', ha, hb, rfl, rfl, -⟩ := col_image hV.lt c1
    obtain ⟨-, c', -, hc, -, rfl, -⟩ := col_image hV.lt c2
    obtain ⟨-, d', -, hd, -, rfl, -⟩ := col_image hV.lt c3
    rw [col_image_iff hp hV.lt ha hb] at c1
    rw [col_image_iff hp hV.lt hb hc] at c2
    rw [col_image_iff hp hV.lt hc hd] at c3
    rw [col_image_iff hp hV.lt hd ha] at c4
    exact hV.sqf a' b' c' d' (fun e => hac (by rw [e])) (fun e => hbd (by rw [e])) c1 c2 c3 c4
  closed a b c c1 c2 c3 := by
    obtain ⟨a', b', ha, hb, rfl, rfl, -⟩ := col_image hV.lt c1
    obtain ⟨-, c', -, hc, -, rfl, -⟩ := col_image hV.lt c2
    rw [col_image_iff hp hV.lt ha hb] at c1
    rw [col_image_iff hp hV.lt hb hc] at c2
    rw [col_image_iff hp hV.lt ha hc] at c3
    have := hV.closed a' b' c' c1 c2 c3
    refine mem_image.2 ⟨_, this, ?_⟩
    simp [image_insert]


/-! ### The triangles of a squarefree graph -/

/-- The triangles of `G` as 3-sets. -/
def triFam {n : ℕ} (G : Gr n) : Fam :=
  ((range n).powersetCard 3).filter (fun t => ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.adj a b = true)

theorem adj_of_col {n : ℕ} {G : Gr n} {a b : ℕ} (h : Col (triFam G) a b) : G.adj a b = true := by
  obtain ⟨hab, t, ht, ha, hb⟩ := h
  exact (mem_filter.1 ht).2 a ha b hb hab

theorem exists_third {t : Finset ℕ} (h3 : t.card = 3) (a b : ℕ) : ∃ c ∈ t, c ≠ a ∧ c ≠ b := by
  by_contra h; push_neg at h
  have : t ⊆ {a, b} := by intro x hx; have := h x hx; by_cases e : x = a <;> simp_all
  have := card_le_card this; have := card_le_two (a := a) (b := b); omega

theorem triFam_valid {n : ℕ} {G : Gr n} (hsq : Squarefree G) : Valid n (triFam G) where
  card3 t ht := (mem_powersetCard.1 (mem_filter.1 ht).1).2
  lt t ht x hx := mem_range.1 ((mem_powersetCard.1 (mem_filter.1 ht).1).1 hx)
  linear t ht t' ht' hne := by
    by_contra hlt; push_neg at hlt
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hlt
    rw [mem_inter] at ha hb
    have h3 := (mem_powersetCard.1 (mem_filter.1 ht).1).2
    have h3' := (mem_powersetCard.1 (mem_filter.1 ht').1).2
    obtain ⟨c, hc, hca, hcb⟩ := exists_third h3 a b
    obtain ⟨c', hc', hca', hcb'⟩ := exists_third h3' a b
    have adj := (mem_filter.1 ht).2
    have adj' := (mem_filter.1 ht').2
    by_cases e : c = c'
    · subst e
      apply hne
      have s1 : ({a, b, c} : Finset ℕ) ⊆ t := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> simp_all
      have s2 : ({a, b, c} : Finset ℕ) ⊆ t' := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> simp_all
      have c3 : ({a, b, c} : Finset ℕ).card = 3 := by
        rw [card_insert_of_notMem (by simp; exact ⟨hab, fun e => hca e.symm⟩), card_pair (Ne.symm hcb)]
      rw [← eq_of_subset_of_card_le s1 (by omega), ← eq_of_subset_of_card_le s2 (by omega)]
    · exact hsq a c b c' hab e (adj a ha.1 c hc (Ne.symm hca)) (adj c hc b hb.1 hcb)
        (adj' b hb.2 c' hc' (Ne.symm hcb')) (adj' c' hc' a ha.2 hca')
  sqf a b c d h1 h2 c1 c2 c3 c4 := hsq a b c d h1 h2 (adj_of_col c1) (adj_of_col c2) (adj_of_col c3) (adj_of_col c4)
  closed a b c c1 c2 c3 := by
    have e1 := adj_of_col c1
    have e2 := adj_of_col c2
    have e3 := adj_of_col c3
    have hab := c1.1
    have hbc := c2.1
    have hac := c3.1
    have ha := (G.bound a b e1).1
    have hb := (G.bound a b e1).2
    have hc := (G.bound b c e2).2
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> simp_all
    · rw [card_insert_of_notMem (by simp; exact ⟨hab, hac⟩), card_pair hbc]
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | assumption | (rw [G.symm]; assumption)

/-! ### `maybeValid` never rejects a valid extension -/

theorem mem_cands {n : ℕ} {t : ℕ × ℕ × ℕ} : t ∈ cands n ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n := by
  obtain ⟨a, b, c⟩ := t
  simp only [cands, List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', c', hc', ⟨h1, h2⟩, rfl, rfl, rfl⟩; exact ⟨h1, h2, hc'⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨a, by omega, b, by omega, c, h3, ⟨h1, h2⟩, rfl, rfl, rfl⟩

theorem mem_triPairs {t : ℕ × ℕ × ℕ} {p : ℕ × ℕ} (hp : p ∈ triPairs t) :
    p.1 ∈ tset t ∧ p.2 ∈ tset t ∧ (t.1 < t.2.1 → t.2.1 < t.2.2 → p.1 ≠ p.2) := by
  obtain ⟨a, b, c⟩ := t
  simp only [triPairs, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tset] <;> omega

theorem maybeValid_of {n : ℕ} {l : List (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ}
    (hV : Valid n (insert (tset t) (fam l))) (hnot : tset t ∉ fam l) (ht : t ∈ cands n) :
    maybeValid n l t = true := by
  rw [mem_cands] at ht
  obtain ⟨h12, h23, -⟩ := ht
  -- a pair of t lies in no base of l
  have nocol : ∀ x y, x ∈ tset t → y ∈ tset t → ¬ Col (fam l) x y := by
    rintro x y hx hy ⟨hxy, s, hs, h1, h2⟩
    have hne : s ≠ tset t := fun e => hnot (e ▸ hs)
    have := hV.linear s (mem_insert_of_mem hs) (tset t) (mem_insert_self _ _) hne
    have := two_le_inter (s := s) (s' := tset t) hxy h1 h2 hx hy
    omega
  have colt : ∀ x y, x ∈ tset t → y ∈ tset t → x ≠ y → Col (insert (tset t) (fam l)) x y :=
    fun x y hx hy hxy => ⟨hxy, tset t, mem_insert_self _ _, hx, hy⟩
  simp only [maybeValid, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    List.mem_range]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_triPairs hp
    cases hc : colB l p.1 p.2
    · rfl
    · exact absurd (colB_iff.1 hc) (nocol _ _ h1 h2)
  · intro p hp c _ d _
    obtain ⟨h1, h2, h3⟩ := mem_triPairs hp
    cases hc : (p.1 != c && p.2 != d && colB' l t p.2 c && colB' l t c d && colB' l t d p.1)
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, colB'_iff] at hc
      obtain ⟨⟨⟨⟨hc1, hd2⟩, x1⟩, x2⟩, x3⟩ := hc
      exact (hV.sqf p.1 p.2 c d hc1 hd2 (colt _ _ h1 h2 (h3 h12 h23)) x1 x2 x3).elim
  · intro p hp c _
    obtain ⟨h1, h2, h3⟩ := mem_triPairs hp
    by_cases hc : colB' l t p.1 c = true ∧ colB' l t p.2 c = true
    · right
      rw [colB'_iff, colB'_iff] at hc
      have hmem := hV.closed p.1 p.2 c (colt _ _ h1 h2 (h3 h12 h23)) hc.2 hc.1
      rw [mem_insert] at hmem
      rcases hmem with e | hs
      · rw [memT_iff, ← e]; simp
      · exact absurd ⟨h3 h12 h23, _, hs, by simp, by simp⟩ (nocol _ _ h1 h2)
    · left; simpa [Bool.not_eq_true'] using hc


/-! ### Permutations and normalised images -/

/-- `p` maps `{0,…,n-1}` onto itself. -/
def Surj' (n : ℕ) (p : ℕ → ℕ) : Prop := ∀ y, y < n → ∃ x, x < n ∧ p x = y

theorem perm_injOn {n : ℕ} {perm : List ℕ} (h : permOK n perm = true) : InjOn' n (applyP perm) := by
  simp only [permOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hlt⟩, hnd⟩ := h
  have get : ∀ x (hx : x < n), applyP perm x = perm[x]'(by omega) := by
    intro x hx; unfold applyP; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine ⟨fun x hx => by rw [get x hx]; exact hlt _ (List.getElem_mem _), fun x y hx hy e => ?_⟩
  rw [get x hx, get y hy] at e
  exact (List.Nodup.getElem_inj_iff hnd).1 e

theorem surj_of_injOn {n : ℕ} {p : ℕ → ℕ} (hp : InjOn' n p) : Surj' n p := by
  intro y hy
  have hsub : (range n).image p ⊆ range n := by
    intro z hz; simp only [mem_image, mem_range] at hz ⊢; obtain ⟨x, hx, rfl⟩ := hz; exact hp.lt x hx
  have hcard : ((range n).image p).card = (range n).card :=
    card_image_of_injOn (fun x hx z hz e => hp.inj x z (mem_range.1 hx) (mem_range.1 hz) e)
  have heq := eq_of_subset_of_card_le hsub (by rw [hcard])
  have hy' : y ∈ range n := mem_range.2 hy
  rw [← heq] at hy'
  simp only [mem_image, mem_range] at hy'
  exact hy'

theorem injOn_comp {n : ℕ} {p p' : ℕ → ℕ} (hp : InjOn' n p) (hp' : InjOn' n p') : InjOn' n (p' ∘ p) :=
  ⟨fun x hx => hp'.lt _ (hp.lt x hx), fun x y hx hy e => hp.inj x y hx hy (hp'.inj _ _ (hp.lt x hx) (hp.lt y hy) e)⟩

theorem tset_sort3 (a b c : ℕ) : tset (sort3 a b c) = {a, b, c} := by
  unfold sort3 tset
  have hperm := List.mergeSort_perm [a, b, c] (fun x y => decide (x ≤ y))
  obtain ⟨x, y, z, hl⟩ := List.length_eq_three.1 (by rw [hperm.length_eq]; rfl : ([a, b, c].mergeSort).length = 3)
  simp only [hl, List.getD_cons_zero, List.getD_cons_succ]
  ext w
  have hw := hperm.mem_iff (a := w)
  rw [hl] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  simp only [mem_insert, mem_singleton]
  exact hw

theorem tset_imageT (perm : List ℕ) (t : ℕ × ℕ × ℕ) : tset (imageT perm t) = (tset t).image (applyP perm) := by
  unfold imageT; rw [tset_sort3]; simp [tset, image_insert]

theorem fam_imageL (perm : List ℕ) (l : List (ℕ × ℕ × ℕ)) :
    fam (imageL perm l) = famImage (applyP perm) (fam l) := by
  unfold imageL fam famImage
  rw [List.toFinset_eq_of_perm _ _ ((List.mergeSort_perm _ _).map tset)]
  ext s; simp [List.mem_map, tset_imageT]


/-! ### The level induction -/

theorem exists_cand {n : ℕ} {s : Finset ℕ} (h3 : s.card = 3) (hlt : ∀ x ∈ s, x < n) :
    ∃ t ∈ cands n, tset t = s := by
  set l := s.sort (· ≤ ·) with hl
  have hlen : l.length = 3 := by rw [hl, length_sort]; exact h3
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.1 hlen
  have hpw : l.Pairwise (· ≤ ·) := pairwise_sort s (· ≤ ·)
  have hnd : l.Nodup := sort_nodup s (· ≤ ·)
  rw [habc] at hpw hnd
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hpw
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
  have hsorted : (a < b ∧ a < c) ∧ b < c := ⟨⟨lt_of_le_of_ne hpw.1.1 hnd.1.1, lt_of_le_of_ne hpw.1.2 hnd.1.2⟩,
    lt_of_le_of_ne hpw.2 hnd.2.1⟩
  have htf : l.toFinset = s := by rw [hl]; exact sort_toFinset _ _
  have hset : ({a, b, c} : Finset ℕ) = s := by
    rw [← htf, habc]; simp
  have hc : c < n := hlt c (hset ▸ by simp)
  refine ⟨(a, b, c), mem_cands.2 ⟨hsorted.1.1, hsorted.2, hc⟩, ?_⟩
  simp only [tset]; exact hset

theorem image_mem_famImage {n : ℕ} {p : ℕ → ℕ} (hp : InjOn' n p) {B : Fam} (hlt : ∀ t ∈ B, ∀ x ∈ t, x < n)
    {s : Finset ℕ} (hs : ∀ x ∈ s, x < n) (h : s.image p ∈ famImage p B) : s ∈ B := by
  simp only [famImage, mem_image] at h
  obtain ⟨s', hs', e⟩ := h
  have : s' = s := by
    ext x; constructor
    · intro hx
      have : p x ∈ s.image p := e ▸ mem_image_of_mem p hx
      obtain ⟨y, hy, hyx⟩ := mem_image.1 this
      rw [hp.inj y x (hs y hy) (hlt s' hs' x hx) hyx] at hy; exact hy
    · intro hx
      have : p x ∈ s'.image p := e.symm ▸ mem_image_of_mem p hx
      obtain ⟨y, hy, hyx⟩ := mem_image.1 this
      rw [hp.inj y x (hlt s' hs' y hy) (hs x hx) hyx] at hy; exact hy
  exact this ▸ hs'

theorem levelOK_spec {n : ℕ} {cur next : Array (List (ℕ × ℕ × ℕ))} {ws : Array (Array Wit)}
    (h : levelOK n cur next ws = true) {i : ℕ} (hi : i < cur.size) {t : ℕ × ℕ × ℕ} (ht : t ∈ cands n)
    (hmv : maybeValid n cur[i]! t = true) :
    ∃ w : Wit, permOK n w.perm = true ∧ w.j < next.size ∧ imageL w.perm (t :: cur[i]!) = next[w.j]! := by
  unfold levelOK at h
  rw [List.all_eq_true] at h
  have := List.all_eq_true.1 (h i (List.mem_range.2 hi)) t ht
  rw [hmv] at this
  simp only [Bool.not_true, Bool.false_or] at this
  split at this
  · exact absurd this (by decide)
  · rename_i w _
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨w, this.1.1, this.1.2, this.2⟩

theorem enum_sound {n : ℕ} {levels : Array (Array (List (ℕ × ℕ × ℕ)))} {wits : Array (Array (Array Wit))}
    (hc : enumCheck n levels wits = true) :
    ∀ k (B : Fam), Valid n B → B.card = k →
      k < levels.size ∧ ∃ i, i < (levels[k]!).size ∧ ∃ p, InjOn' n p ∧ famImage p B = fam ((levels[k]!)[i]!) := by
  unfold enumCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨hpos, h0⟩, -⟩, hlev⟩ := hc
  intro k
  induction k with
  | zero =>
    intro B _ hB
    rw [card_eq_zero] at hB; subst hB
    refine ⟨hpos, 0, by rw [h0]; decide, id, ⟨fun x hx => hx, fun x y _ _ e => e⟩, ?_⟩
    rw [h0]; simp [famImage, fam]
  | succ k ih =>
    intro B hV hB
    obtain ⟨s, hs⟩ : B.Nonempty := card_pos.1 (by omega)
    have hV' := hV.erase s
    obtain ⟨hk, i, hi, p, hp, himg⟩ := ih (B.erase s) hV' (by rw [card_erase_of_mem hs]; omega)
    have hs3 := hV.card3 s hs
    have hslt := hV.lt s hs
    have hs'3 : (s.image p).card = 3 := by rw [card_image_of hp hslt]; exact hs3
    obtain ⟨t, htc, hts⟩ := exists_cand hs'3 (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx; exact hp.lt y (hslt y hy))
    set M := (levels[k]!)[i]! with hM
    have hBins : B = insert s (B.erase s) := (insert_erase hs).symm
    have himgB : famImage p B = fam (t :: M) := by
      rw [hBins, famImage_insert, himg, fam_cons, hts]
    have hVt : Valid n (fam (t :: M)) := himgB ▸ hV.image hp
    have hnot : tset t ∉ fam M := by
      rw [hts, ← himg]
      intro hmem
      exact (notMem_erase s B) (image_mem_famImage hp hV'.lt hslt hmem)
    rw [fam_cons] at hVt
    have hmv := maybeValid_of hVt hnot htc
    obtain ⟨w, hperm, hj, heq⟩ := levelOK_spec (hlev k hk) hi htc hmv
    have hk1 : k + 1 < levels.size := by
      by_contra hno
      rw [Array.getElem?_eq_none (by omega)] at hj
      simp at hj
    rw [Array.getElem?_eq_getElem hk1, Option.getD_some] at hj heq
    refine ⟨hk1, w.j, by simpa [getElem!_pos levels (k + 1) hk1] using hj, applyP w.perm ∘ p,
      injOn_comp hp (perm_injOn hperm), ?_⟩
    rw [← famImage_comp, himgB, ← fam_imageL, heq]
    simp [getElem!_pos levels (k + 1) hk1]

end SkyLadder

namespace SkyLadder
open Finset

theorem tset_card3_distinct {t : ℕ × ℕ × ℕ} (h : (tset t).card = 3) : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
  obtain ⟨x, y, z⟩ := t
  simp only [tset] at h ⊢
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e
  · have hs : ({x, x, z} : Finset ℕ) ⊆ {x, z} := by intro w hw; simp only [mem_insert, mem_singleton] at hw ⊢; tauto
    have := card_le_card hs; have := card_le_two (a := x) (b := z); omega
  · have hs : ({x, y, y} : Finset ℕ) ⊆ {x, y} := by intro w hw; simp only [mem_insert, mem_singleton] at hw ⊢; tauto
    have := card_le_card hs; have := card_le_two (a := x) (b := y); omega
  · have hs : ({x, y, x} : Finset ℕ) ⊆ {x, y} := by intro w hw; simp only [mem_insert, mem_singleton] at hw ⊢; tauto
    have := card_le_card hs; have := card_le_two (a := x) (b := y); omega


theorem tset_of_triMatch {t : ℕ × ℕ × ℕ} {a b c : ℕ} (h : triMatch t a b c = true) : tset t = {a, b, c} := by
  obtain ⟨x, y, z⟩ := t
  simp only [triMatch, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩ <;> ext w <;> simp only [tset, mem_insert, mem_singleton] <;> tauto

theorem triMatch_of_tset {t : ℕ × ℕ × ℕ} {a b c : ℕ} (h : tset t = {a, b, c}) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : triMatch t a b c = true := by
  obtain ⟨x, y, z⟩ := t
  have hx : x ∈ ({a, b, c} : Finset ℕ) := h ▸ (by simp [tset])
  have hy : y ∈ ({a, b, c} : Finset ℕ) := h ▸ (by simp [tset])
  have hz : z ∈ ({a, b, c} : Finset ℕ) := h ▸ (by simp [tset])
  have ha : a ∈ tset (x, y, z) := h ▸ (by simp)
  have hb : b ∈ tset (x, y, z) := h ▸ (by simp)
  have hc : c ∈ tset (x, y, z) := h ▸ (by simp)
  simp only [tset, mem_insert, mem_singleton] at hx hy hz ha hb hc
  simp only [triMatch, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    simp_all <;> omega

theorem mem_triFam_of {n : ℕ} {G : Gr n} {a b c : ℕ} (h : IsTri G a b c) : ({a, b, c} : Finset ℕ) ∈ triFam G := by
  obtain ⟨e1, e2, e3⟩ := h
  have hab : a ≠ b := fun e => by subst e; rw [G.irrefl] at e1; exact absurd e1 (by decide)
  have hbc : b ≠ c := fun e => by subst e; rw [G.irrefl] at e2; exact absurd e2 (by decide)
  have hac : a ≠ c := fun e => by subst e; rw [G.irrefl] at e3; exact absurd e3 (by decide)
  have ha := (G.bound a b e1).1
  have hb := (G.bound a b e1).2
  have hc := (G.bound b c e2).2
  refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
  · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> simp_all
  · rw [card_insert_of_notMem (by simp; exact ⟨hab, hac⟩), card_pair hbc]
  · intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | assumption | (rw [G.symm]; assumption)

theorem mem_levels {levels : Array (Array (List (ℕ × ℕ × ℕ)))} {k i : ℕ} (hk : k < levels.size)
    (hi : i < (levels[k]!).size) : (levels[k]!)[i]! ∈ levels.toList.flatMap (·.toList) := by
  rw [List.mem_flatMap]
  refine ⟨levels[k]!, ?_, ?_⟩
  · rw [getElem!_pos levels k hk]; exact Array.getElem_mem_toList hk
  · rw [getElem!_pos (levels[k]!) i hi]; exact Array.getElem_mem_toList hi

/-- **Enumeration soundness.** A passing level certificate makes its covering families a complete
list of basis structures. -/
theorem enumComplete_of {n : ℕ} {levels : Array (Array (List (ℕ × ℕ × ℕ)))} {wits : Array (Array (Array Wit))}
    (hc : enumCheck n levels wits = true) : EnumComplete n (finalStructs n levels) := by
  intro G hsq hT
  have hV := triFam_valid hsq
  obtain ⟨hk, i, hi, p, hp, himg⟩ := enum_sound hc _ _ hV rfl
  set M := (levels[(triFam G).card]!)[i]! with hM
  have hsurj := surj_of_injOn hp
  classical
  let q : ℕ → ℕ := fun y => if h : y < n then Classical.choose (hsurj y h) else y
  have hq : ∀ y, y < n → q y < n ∧ p (q y) = y := by
    intro y hy; simp only [q, dif_pos hy]; exact Classical.choose_spec (hsurj y hy)
  let r : Relab n :=
    { q, p, hq := fun y hy => (hq y hy).1, hp := hp.lt, pq := fun y hy => (hq y hy).2,
      qp := fun x hx => hp.inj _ _ (hq _ (hp.lt x hx)).1 hx (hq _ (hp.lt x hx)).2 }
  have hVM : Valid n (fam M) := himg ▸ hV.image hp
  refine ⟨{ n, bases := M }, ?_, r, rfl, ?_⟩
  · -- M covers every vertex, so it is one of the final structures
    unfold finalStructs
    rw [List.mem_map]
    refine ⟨M, List.mem_filter.2 ⟨mem_levels hk hi, ?_⟩, rfl⟩
    unfold covers
    rw [List.all_eq_true]
    intro v hv
    rw [List.mem_range] at hv
    obtain ⟨u, hu, rfl⟩ := hsurj v hv
    obtain ⟨b, c, htri⟩ := hT u hu
    have hT' := mem_triFam_of htri
    have : ({u, b, c} : Finset ℕ).image p ∈ fam M := himg ▸ mem_image_of_mem _ hT'
    obtain ⟨t, ht, hte⟩ := mem_fam.1 this
    rw [List.any_eq_true]
    exact ⟨t, ht, memT_iff.2 (hte ▸ mem_image_of_mem p (by simp))⟩
  · intro a b c
    simp only
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [relabel_adj] at h1 h2 h3
      have htri : IsTri G (q a) (q b) (q c) := ⟨h1.2.2, h2.2.2, h3.2.2⟩
      have hmem := mem_triFam_of htri
      have himgT : ({q a, q b, q c} : Finset ℕ).image p ∈ fam M := himg ▸ mem_image_of_mem _ hmem
      have heq : ({q a, q b, q c} : Finset ℕ).image p = {a, b, c} := by
        simp [image_insert, (hq a h1.1).2, (hq b h1.2.1).2, (hq c h2.2.1).2]
      rw [heq] at himgT
      obtain ⟨t, ht, hte⟩ := mem_fam.1 himgT
      have hab : a ≠ b := fun e => by subst e; have := (relabel G r).irrefl a; rw [relabel_adj.2 h1] at this; simp at this
      have hbc : b ≠ c := fun e => by subst e; have := (relabel G r).irrefl b; rw [relabel_adj.2 h2] at this; simp at this
      have hac : a ≠ c := fun e => by subst e; have := (relabel G r).irrefl a; rw [relabel_adj.2 h3] at this; simp at this
      unfold isBase; rw [List.any_eq_true]
      exact ⟨t, ht, triMatch_of_tset hte hab hbc hac⟩
    · intro hb
      unfold isBase at hb
      rw [List.any_eq_true] at hb
      obtain ⟨t, ht, hm⟩ := hb
      have hts := tset_of_triMatch hm
      have hmemM : ({a, b, c} : Finset ℕ) ∈ fam M := hts ▸ mem_fam.2 ⟨t, ht, rfl⟩
      have h3 : ({a, b, c} : Finset ℕ).card = 3 := hVM.card3 _ hmemM
      have hd := tset_card3_distinct (t := (a, b, c)) (by simpa [tset] using h3)
      simp only at hd
      rw [← himg] at hmemM
      simp only [famImage, mem_image] at hmemM
      obtain ⟨T, hT', hTe⟩ := hmemM
      have hTadj := (mem_filter.1 hT').2
      have hTlt : ∀ x ∈ T, x < n := fun x hx => mem_range.1 ((mem_powersetCard.1 (mem_filter.1 hT').1).1 hx)
      have pre : ∀ y ∈ ({a, b, c} : Finset ℕ), ∃ u ∈ T, p u = y := by
        intro y hy; rw [← hTe] at hy; simpa using hy
      obtain ⟨u, hu, rfl⟩ := pre a (by simp)
      obtain ⟨v, hv, rfl⟩ := pre b (by simp)
      obtain ⟨w, hw, rfl⟩ := pre c (by simp)
      have hun := hTlt u hu
      have hvn := hTlt v hv
      have hwn := hTlt w hw
      have quv : r.q (p u) = u := r.qp u hun
      have qvv : r.q (p v) = v := r.qp v hvn
      have qww : r.q (p w) = w := r.qp w hwn
      have huv : u ≠ v := fun e => hd.1 (by rw [e])
      have hvw : v ≠ w := fun e => hd.2.1 (by rw [e])
      have huw : u ≠ w := fun e => hd.2.2 (by rw [e])
      refine ⟨relabel_adj.2 ⟨hp.lt u hun, hp.lt v hvn, ?_⟩, relabel_adj.2 ⟨hp.lt v hvn, hp.lt w hwn, ?_⟩,
        relabel_adj.2 ⟨hp.lt u hun, hp.lt w hwn, ?_⟩⟩
      · rw [quv, qvv]; exact hTadj u hu v hv huv
      · rw [qvv, qww]; exact hTadj v hv w hw hvw
      · rw [quv, qww]; exact hTadj u hu w hw huw

end SkyLadder
