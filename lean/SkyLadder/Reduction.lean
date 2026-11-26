/-
From vectors to graphs. A KS set `V` all of whose proper subsets... more precisely, a KS set such that
no KS set has fewer vectors, has an orthogonality graph that is squarefree, not colourable, of minimum
degree 3, with every vertex in a triangle, and which contains no graph that fails to embed in ℝ³.
-/
import SkyLadder.Graph
import SkyLadder.Geometry
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic

namespace SkyLadder
open Classical

/-- `H` embeds weakly in ℝ³: pairwise non-parallel vectors, orthogonal along the edges of `H`. -/
def WeakEmb (H : Obs) : Prop :=
  ∃ φ : Nat → V3, (∀ i j, i < H.m → j < H.m → i ≠ j → NonPar (φ i) (φ j)) ∧
    ∀ e ∈ H.edges, Orth (φ e.1) (φ e.2)

/-- Every vertex lies in a triangle. -/
def InTri {n : Nat} (G : Gr n) : Prop := ∀ v, v < n → ∃ b c, IsTri G v b c

theorem orth_comm {x y : V3} : Orth x y ↔ Orth y x := by
  unfold Orth; rw [real_inner_comm]

theorem nonpar_ne_zero {x y : V3} (h : NonPar x y) : x ≠ 0 := by
  intro hx; have := h.ne_zero 0; simp [hx] at this

theorem nonpar_symm {x y : V3} (h : NonPar x y) : NonPar y x := by
  unfold NonPar at *
  rw [LinearIndependent.pair_iff] at *
  intro s t hst; have := h t s (by rw [add_comm]; exact hst); exact ⟨this.2, this.1⟩

section
variable (V : Finset V3)

/-- The vectors of `V`, indexed by `0, …, |V|-1`. -/
noncomputable def vec (i : Nat) : V3 :=
  if h : i < V.card then ((V.equivFin.symm ⟨i, h⟩ : V) : V3) else 0

theorem vec_mem {i : Nat} (h : i < V.card) : vec V i ∈ V := by
  unfold vec; rw [dif_pos h]; exact (V.equivFin.symm ⟨i, h⟩).2

theorem vec_inj {i j : Nat} (hi : i < V.card) (hj : j < V.card) (h : vec V i = vec V j) : i = j := by
  unfold vec at h; rw [dif_pos hi, dif_pos hj] at h
  have := V.equivFin.symm.injective (Subtype.ext h)
  simpa using congrArg Fin.val this

theorem vec_surj {x : V3} (hx : x ∈ V) : ∃ i, i < V.card ∧ vec V i = x := by
  refine ⟨(V.equivFin ⟨x, hx⟩).1, (V.equivFin ⟨x, hx⟩).2, ?_⟩
  unfold vec; rw [dif_pos (V.equivFin ⟨x, hx⟩).2]; simp

/-- The orthogonality graph of `V`. -/
noncomputable def orthGraph : Gr V.card where
  adj i j := decide (i < V.card ∧ j < V.card ∧ i ≠ j ∧ Orth (vec V i) (vec V j))
  symm a b := by
    simp only [decide_eq_decide]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, Ne.symm h3, orth_comm.1 h4⟩
  irrefl a := by simp
  bound a b h := by simp only [decide_eq_true_eq] at h; exact ⟨h.1, h.2.1⟩

theorem adj_iff {i j : Nat} : (orthGraph V).adj i j = true ↔
    i < V.card ∧ j < V.card ∧ i ≠ j ∧ Orth (vec V i) (vec V j) := by
  simp [orthGraph]

end

/-! ### Squarefree -/

theorem orthGraph_squarefree {V : Finset V3} (hA : Admissible V) : Squarefree (orthGraph V) := by
  intro a b c d hac hbd hab hbc hcd hda
  rw [adj_iff] at hab hbc hcd hda
  have hnp : NonPar (vec V a) (vec V c) :=
    hA _ (vec_mem V hab.1) _ (vec_mem V hbc.2.1) (fun e => hac (vec_inj V hab.1 hbc.2.1 e))
  have hnp2 : NonPar (vec V b) (vec V d) :=
    hA _ (vec_mem V hab.2.1) _ (vec_mem V hcd.2.1) (fun e => hbd (vec_inj V hab.2.1 hcd.2.1 e))
  exact common_perp hnp hab.2.2.2 (orth_comm.1 hbc.2.2.2) (orth_comm.1 hda.2.2.2) hcd.2.2.2 hnp2

/-! ### Non-colourability -/

theorem ne_zero_of_mem {V : Finset V3} (hA : Admissible V) (h2 : 2 ≤ V.card) {x : V3} (hx : x ∈ V) :
    x ≠ 0 := by
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (s := V) (by omega) x
  exact nonpar_ne_zero (hA x hx y hy (Ne.symm hyx))

theorem orth_self {x : V3} (h : Orth x x) : x = 0 := by
  unfold Orth at h; exact inner_self_eq_zero.1 h

/-- A colouring of the orthogonality graph is a colouring of the vectors. -/
theorem not_colourable_of_KS {V : Finset V3} (hKS : IsKS V) (h2 : 2 ≤ V.card) :
    ¬ Colourable (orthGraph V) := by
  rintro ⟨f, hedge, htri⟩
  apply hKS.2
  refine ⟨fun x => if hx : x ∈ V then f (V.equivFin ⟨x, hx⟩).1 else false, ?_, ?_⟩
  · intro x hx y hy hxy ⟨hfx, hfy⟩
    simp only [dif_pos hx, dif_pos hy] at hfx hfy
    by_cases e : x = y
    · subst e; exact ne_zero_of_mem hKS.1 h2 hx (orth_self hxy)
    · apply hedge (V.equivFin ⟨x, hx⟩).1 (V.equivFin ⟨y, hy⟩).1 _ ⟨hfx, hfy⟩
      rw [adj_iff]
      refine ⟨(V.equivFin _).2, (V.equivFin _).2, ?_, ?_⟩
      · intro h; apply e
        have := V.equivFin.injective (Fin.ext h); simpa using congrArg Subtype.val this
      · unfold vec; rw [dif_pos (V.equivFin _).2, dif_pos (V.equivFin _).2]; simpa using hxy
  · intro x hx y hy z hz hxy hyz hxz oxy oyz oxz
    simp only [dif_pos hx, dif_pos hy, dif_pos hz]
    have key : ∀ (u : V3) (hu : u ∈ V), vec V (V.equivFin ⟨u, hu⟩).1 = u := by
      intro u hu; unfold vec; rw [dif_pos (V.equivFin _).2]; simp
    have ne : ∀ (u w : V3) (hu : u ∈ V) (hw : w ∈ V), u ≠ w →
        (V.equivFin ⟨u, hu⟩).1 ≠ (V.equivFin ⟨w, hw⟩).1 := by
      intro u w hu hw huw h; apply huw
      have := V.equivFin.injective (Fin.ext h); simpa using congrArg Subtype.val this
    apply htri
    refine ⟨?_, ?_, ?_⟩ <;> rw [adj_iff] <;>
      refine ⟨(V.equivFin _).2, (V.equivFin _).2, ne _ _ _ _ ‹_›, ?_⟩ <;> rw [key, key] <;> assumption

/-! ### Minimality: degree ≥ 3 and every vertex in a triangle -/

/-- Extending a colouring of `V \ {x}` to `V` by a value at `x`. -/
noncomputable def extend (g : V3 → Bool) (x : V3) (b : Bool) : V3 → Bool := fun y => if y = x then b else g y

theorem admissible_erase {V : Finset V3} (hA : Admissible V) (x : V3) : Admissible (V.erase x) :=
  fun a ha b hb hab => hA a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab

/-- If `x ∈ V` lies in no triple of mutually orthogonal vectors, any colouring of `V \ {x}` extends
by colouring `x` with 0. -/
theorem extend_zero {V : Finset V3} {x : V3} {g : V3 → Bool} (hg : VColouring (V.erase x) g)
    (hnotri : ∀ y ∈ V, ∀ z ∈ V, y ≠ x → z ≠ x → y ≠ z → Orth x y → Orth x z → Orth y z → False) :
    VColouring V (extend g x false) := by
  obtain ⟨he, ht⟩ := hg
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab ⟨hfa, hfb⟩
    unfold extend at hfa hfb
    by_cases ea : a = x
    · simp [ea] at hfa
    by_cases eb : b = x
    · simp [eb] at hfb
    simp only [ea, eb, if_false] at hfa hfb
    exact he a (Finset.mem_erase.2 ⟨ea, ha⟩) b (Finset.mem_erase.2 ⟨eb, hb⟩) hab ⟨hfa, hfb⟩
  · intro a ha b hb c hc hab hbc hac oab obc oac
    unfold extend
    by_cases ea : a = x
    · subst ea; exact absurd (hnotri b hb c hc (Ne.symm hab) (Ne.symm hac) hbc oab oac obc) id
    by_cases eb : b = x
    · subst eb; exact absurd (hnotri a ha c hc hab (Ne.symm hbc) hac (orth_comm.1 oab) obc oac) id
    by_cases ec : c = x
    · subst ec; exact absurd (hnotri a ha b hb hac hbc hab (orth_comm.1 oac) (orth_comm.1 obc) oab) id
    simp only [ea, eb, ec, if_false]
    exact ht a (Finset.mem_erase.2 ⟨ea, ha⟩) b (Finset.mem_erase.2 ⟨eb, hb⟩) c (Finset.mem_erase.2 ⟨ec, hc⟩)
      hab hbc hac oab obc oac

/-- If `x ∈ V` has at most two orthogonal partners in `V`, any colouring of `V \ {x}` extends. -/
theorem extend_low_degree {V : Finset V3} {x : V3} (hx : x ∈ V) {g : V3 → Bool}
    (hg : VColouring (V.erase x) g) (hx0 : ¬ Orth x x)
    (hdeg : ∀ y ∈ V, ∀ z ∈ V, ∀ w ∈ V, y ≠ x → z ≠ x → w ≠ x → y ≠ z → y ≠ w → z ≠ w →
      Orth x y → Orth x z → Orth x w → False) :
    ∃ b, VColouring V (extend g x b) := by
  obtain ⟨he, ht⟩ := hg
  -- is there a triangle through x whose other two vertices are both 0?
  by_cases hbad : ∃ y ∈ V, ∃ z ∈ V, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ Orth x y ∧ Orth x z ∧ Orth y z ∧
      g y = false ∧ g z = false
  · obtain ⟨y, hy, z, hz, hyx, hzx, hyz, oxy, oxz, oyz, gy, gz⟩ := hbad
    -- every neighbour of x is y or z
    have nb : ∀ w ∈ V, w ≠ x → Orth x w → w = y ∨ w = z := by
      intro w hw hwx oxw
      by_contra h; push_neg at h
      exact hdeg y hy z hz w hw hyx hzx hwx hyz (Ne.symm h.1) (Ne.symm h.2) oxy oxz oxw
    refine ⟨true, ?_, ?_⟩
    · intro a ha b hb hab ⟨hfa, hfb⟩
      unfold extend at hfa hfb
      by_cases ea : a = x
      · subst ea
        by_cases eb : b = a
        · subst eb; exact hx0 hab
        simp only [eb, if_false] at hfb
        rcases nb b hb eb hab with rfl | rfl
        · rw [gy] at hfb; exact absurd hfb (by decide)
        · rw [gz] at hfb; exact absurd hfb (by decide)
      by_cases eb : b = x
      · subst eb
        simp only [ea, if_false] at hfa
        rcases nb a ha ea (orth_comm.1 hab) with rfl | rfl
        · rw [gy] at hfa; exact absurd hfa (by decide)
        · rw [gz] at hfa; exact absurd hfa (by decide)
      simp only [ea, eb, if_false] at hfa hfb
      exact he a (Finset.mem_erase.2 ⟨ea, ha⟩) b (Finset.mem_erase.2 ⟨eb, hb⟩) hab ⟨hfa, hfb⟩
    · intro a ha b hb c hc hab hbc hac oab obc oac
      unfold extend
      by_cases ea : a = x; · simp [ea]
      by_cases eb : b = x; · simp [eb]
      by_cases ec : c = x; · simp [ec]
      simp only [ea, eb, ec, if_false]
      exact ht a (Finset.mem_erase.2 ⟨ea, ha⟩) b (Finset.mem_erase.2 ⟨eb, hb⟩) c
        (Finset.mem_erase.2 ⟨ec, hc⟩) hab hbc hac oab obc oac
  · push_neg at hbad
    refine ⟨false, ?_, ?_⟩
    · intro a ha b hb hab ⟨hfa, hfb⟩
      unfold extend at hfa hfb
      by_cases ea : a = x; · simp [ea] at hfa
      by_cases eb : b = x; · simp [eb] at hfb
      simp only [ea, eb, if_false] at hfa hfb
      exact he a (Finset.mem_erase.2 ⟨ea, ha⟩) b (Finset.mem_erase.2 ⟨eb, hb⟩) hab ⟨hfa, hfb⟩
    · intro a ha b hb c hc hab hbc hac oab obc oac
      unfold extend
      -- a triangle through x has one of its other two vertices coloured 1
      have two : ∀ y ∈ V, ∀ z ∈ V, y ≠ x → z ≠ x → y ≠ z → Orth x y → Orth x z → Orth y z →
          g y = true ∨ g z = true := by
        intro y hy z hz hyx hzx hyz oxy oxz oyz
        by_contra h; push_neg at h
        simp only [ne_eq, Bool.not_eq_true] at h
        exact (hbad y hy z hz hyx hzx hyz oxy oxz oyz h.1) h.2
      by_cases ea : a = x
      · subst ea
        have hb' : b ≠ a := Ne.symm hab
        have hc' : c ≠ a := Ne.symm hac
        simp only [hb', hc', if_false, if_true]
        rcases two b hb c hc hb' hc' hbc oab oac obc with h | h <;> simp [h]
      by_cases eb : b = x
      · subst eb
        have hc' : c ≠ b := Ne.symm hbc
        simp only [ea, hc', if_false, if_true]
        rcases two a ha c hc ea hc' hac (orth_comm.1 oab) obc oac with h | h <;> simp [h]
      by_cases ec : c = x
      · subst ec
        simp only [ea, eb, if_false, if_true]
        rcases two a ha b hb ea eb hab (orth_comm.1 oac) (orth_comm.1 obc) oab with h | h <;> simp [h]
      simp only [ea, eb, ec, if_false]
      exact ht a (Finset.mem_erase.2 ⟨ea, ha⟩) b (Finset.mem_erase.2 ⟨eb, hb⟩) c
        (Finset.mem_erase.2 ⟨ec, hc⟩) hab hbc hac oab obc oac


/-! ### The reduction theorem -/

theorem three_le_count {n : Nat} {p : Nat → Bool} {j k l : Nat} (hj : j < n) (hk : k < n) (hl : l < n)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (pj : p j = true) (pk : p k = true) (pl : p l = true) :
    3 ≤ ((List.range n).filter p).length := by
  have hnd : ((List.range n).filter p).Nodup := (List.nodup_range).filter p
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : ({j, k, l} : Finset Nat) ⊆ ((List.range n).filter p).toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    rcases hx with rfl | rfl | rfl <;> simp_all
  have h3 : ({j, k, l} : Finset Nat).card = 3 := Finset.card_eq_three.2 ⟨j, k, l, hjk, hjl, hkl, rfl⟩
  have := Finset.card_le_card hsub
  omega

theorem two_le_card_of_KS {V : Finset V3} (hKS : IsKS V) : 2 ≤ V.card := by
  by_contra h
  push_neg at h
  apply hKS.2
  refine ⟨fun _ => false, ?_, ?_⟩
  · intro x _ y _ _ h; simp at h
  · intro x hx y hy z hz hxy _ _ _ _ _
    exact absurd (Finset.card_le_one.1 (by omega) x hx y hy) hxy

theorem colourable_erase {V : Finset V3} (hKS : IsKS V)
    (hmin : ∀ W : Finset V3, W.card < V.card → ¬ IsKS W) {x : V3} (hx : x ∈ V) :
    ∃ g, VColouring (V.erase x) g := by
  have hlt : (V.erase x).card < V.card := Finset.card_erase_lt_of_mem hx
  have := hmin _ hlt
  unfold IsKS at this
  push_neg at this
  exact this (admissible_erase hKS.1 x)

/-- **Reduction.** If `V` is a KS set and no KS set is smaller, its orthogonality graph is reduced,
has every vertex in a triangle, and every graph it contains embeds weakly in ℝ³. -/
theorem reduce {V : Finset V3} (hKS : IsKS V) (hmin : ∀ W : Finset V3, W.card < V.card → ¬ IsKS W) :
    Reduced (orthGraph V) ∧ InTri (orthGraph V) ∧ ∀ H, Contains (orthGraph V) H → WeakEmb H := by
  have h2 := two_le_card_of_KS hKS
  have hA := hKS.1
  refine ⟨⟨orthGraph_squarefree hA, ?_, not_colourable_of_KS hKS h2⟩, ?_, ?_⟩
  · -- minimum degree 3
    intro v hv
    by_contra hlow
    push_neg at hlow
    have hx := vec_mem V hv
    obtain ⟨g, hg⟩ := colourable_erase hKS hmin hx
    have hx0 : ¬ Orth (vec V v) (vec V v) := fun h => ne_zero_of_mem hA h2 hx (orth_self h)
    obtain ⟨b, hb⟩ := extend_low_degree hx hg hx0 (by
      intro y hy z hz w hw hyx hzx hwx hyz hyw hzw oy oz ow
      obtain ⟨j, hj, rfl⟩ := vec_surj V hy
      obtain ⟨k, hk, rfl⟩ := vec_surj V hz
      obtain ⟨l, hl, rfl⟩ := vec_surj V hw
      have := three_le_count (p := (orthGraph V).adj v) hj hk hl
        (fun e => hyz (by rw [e])) (fun e => hyw (by rw [e])) (fun e => hzw (by rw [e]))
        ((adj_iff V).2 ⟨hv, hj, fun e => hyx (by rw [e]), oy⟩)
        ((adj_iff V).2 ⟨hv, hk, fun e => hzx (by rw [e]), oz⟩)
        ((adj_iff V).2 ⟨hv, hl, fun e => hwx (by rw [e]), ow⟩)
      unfold nbrCount at hlow
      omega)
    exact hKS.2 ⟨_, hb⟩
  · -- every vertex in a triangle
    intro v hv
    by_contra hno
    push_neg at hno
    have hx := vec_mem V hv
    obtain ⟨g, hg⟩ := colourable_erase hKS hmin hx
    apply hKS.2
    refine ⟨_, extend_zero hg ?_⟩
    intro y hy z hz hyx hzx hyz oy oz oyz
    obtain ⟨j, hj, rfl⟩ := vec_surj V hy
    obtain ⟨k, hk, rfl⟩ := vec_surj V hz
    exact hno j k ⟨(adj_iff V).2 ⟨hv, hj, fun e => hyx (by rw [e]), oy⟩,
      (adj_iff V).2 ⟨hj, hk, fun e => hyz (by rw [e]), oyz⟩,
      (adj_iff V).2 ⟨hv, hk, fun e => hzx (by rw [e]), oz⟩⟩
  · -- contained graphs embed
    rintro H ⟨f, hinj, hlt, hedge⟩
    refine ⟨fun i => vec V (f i), ?_, ?_⟩
    · intro i j hi hj hij
      exact hA _ (vec_mem V (hlt i hi)) _ (vec_mem V (hlt j hj))
        (fun e => hij (hinj i j hi hj (vec_inj V (hlt i hi) (hlt j hj) e)))
    · intro e he
      exact ((adj_iff V).1 (hedge e he)).2.2.2

end SkyLadder
