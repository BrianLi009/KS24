/-
From per-structure checks to the per-order statement `CombOrder`.

`EnumComplete n L`: every squarefree graph on `n` vertices with every vertex in a triangle has, after
relabelling its vertices, exactly the bases of some structure in `L` as its triangles. (This is the
enumeration claim, certified separately.) Together with a passing `check` for every structure in `L`
it gives `CombOrder lib n`.
-/
import SkyLadder.EncodeSound
import SkyLadder.Assembly

namespace SkyLadder
open Std.Tactic.BVDecide

variable {n : Nat}

/-- A bijection of `{0, …, n-1}` given by mutually inverse maps. -/
structure Relab (n : Nat) where
  q : Nat → Nat
  p : Nat → Nat
  hq : ∀ i, i < n → q i < n
  hp : ∀ i, i < n → p i < n
  pq : ∀ i, i < n → p (q i) = i
  qp : ∀ i, i < n → q (p i) = i

/-- Relabel `G`: vertex `i` of the new graph is vertex `q i` of `G`. -/
def relabel (G : Gr n) (r : Relab n) : Gr n where
  adj i j := decide (i < n) && decide (j < n) && G.adj (r.q i) (r.q j)
  symm a b := by rw [G.symm]; cases decide (a < n) <;> cases decide (b < n) <;> rfl
  irrefl a := by simp [G.irrefl]
  bound a b h := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2⟩

theorem relabel_adj {G : Gr n} {r : Relab n} {i j : Nat} :
    (relabel G r).adj i j = true ↔ i < n ∧ j < n ∧ G.adj (r.q i) (r.q j) = true := by
  simp [relabel, and_assoc]

theorem q_inj (r : Relab n) {i j : Nat} (hi : i < n) (hj : j < n) (h : r.q i = r.q j) : i = j := by
  rw [← r.pq i hi, ← r.pq j hj, h]

theorem relabel_squarefree {G : Gr n} (r : Relab n) (h : Squarefree G) : Squarefree (relabel G r) := by
  intro a b c d hac hbd hab hbc hcd hda
  rw [relabel_adj] at hab hbc hcd hda
  exact h (r.q a) (r.q b) (r.q c) (r.q d) (fun e => hac (q_inj r hab.1 hbc.2.1 e))
    (fun e => hbd (q_inj r hab.2.1 hcd.2.1 e)) hab.2.2 hbc.2.2 hcd.2.2 hda.2.2

theorem nbrCount_eq_card (G : Gr n) (v : Nat) :
    nbrCount G v = ((Finset.range n).filter (fun u => G.adj v u = true)).card := by
  unfold nbrCount
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  congr 1
  ext u; simp [List.mem_filter, List.mem_range]

theorem relabel_nbrCount {G : Gr n} (r : Relab n) {v : Nat} (hv : v < n) :
    nbrCount (relabel G r) v = nbrCount G (r.q v) := by
  rw [nbrCount_eq_card, nbrCount_eq_card]
  apply Finset.card_bij (fun u _ => r.q u)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range, relabel_adj] at hu ⊢
    exact ⟨r.hq u hu.1, hu.2.2.2⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    exact q_inj r ha.1 hb.1 hab
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_range] at hw
    refine ⟨r.p w, ?_, r.qp w hw.1⟩
    simp only [Finset.mem_filter, Finset.mem_range, relabel_adj]
    exact ⟨r.hp w hw.1, hv, r.hp w hw.1, by rw [r.qp w hw.1]; exact hw.2⟩

theorem relabel_minDeg {G : Gr n} (r : Relab n) (h : MinDeg3 G) : MinDeg3 (relabel G r) := by
  intro v hv
  rw [relabel_nbrCount r hv]
  exact h _ (r.hq v hv)

theorem relabel_not_colourable {G : Gr n} (r : Relab n) (h : ¬ Colourable G) : ¬ Colourable (relabel G r) := by
  rintro ⟨f, hedge, htri⟩
  apply h
  refine ⟨fun a => f (r.p a), ?_, ?_⟩
  · intro a b hab hf
    have ha := (G.bound a b hab).1
    have hb := (G.bound a b hab).2
    apply hedge (r.p a) (r.p b) _ hf
    rw [relabel_adj, r.qp a ha, r.qp b hb]
    exact ⟨r.hp a ha, r.hp b hb, hab⟩
  · intro a b c ⟨hab, hbc, hac⟩
    have ha := (G.bound a b hab).1
    have hb := (G.bound a b hab).2
    have hc := (G.bound b c hbc).2
    apply htri (r.p a) (r.p b) (r.p c)
    refine ⟨?_, ?_, ?_⟩ <;> rw [relabel_adj] <;>
      simp only [r.qp a ha, r.qp b hb, r.qp c hc] <;> exact ⟨r.hp _ ‹_›, r.hp _ ‹_›, ‹_›⟩

theorem relabel_obsFree {G : Gr n} (r : Relab n) {lib : Array Obs} (h : ObsFree G lib) :
    ObsFree (relabel G r) lib := by
  intro H hH ⟨f, hinj, hlt, hedge⟩
  apply h H hH
  refine ⟨fun i => r.q (f i), ?_, fun i hi => r.hq _ (hlt i hi), ?_⟩
  · intro i j hi hj e; exact hinj i j hi hj (q_inj r (hlt i hi) (hlt j hj) e)
  · intro e he; exact (relabel_adj.1 (hedge e he)).2.2

/-- The enumeration claim for order `n`. -/
def EnumComplete (n : Nat) (L : List Struc) : Prop :=
  ∀ G : Gr n, Squarefree G → InTri G →
    ∃ S ∈ L, ∃ (r : Relab n) (hS : S.n = n), TriSetEq (hS ▸ relabel G r) S

/-- All structures of `L` are closed by the verified checker. -/
def AllChecked (lib : Array Obs) (L : List Struc) : Prop :=
  ∀ S ∈ L, ∃ items proof, check S lib items proof = true

theorem combOrder_of {lib : Array Obs} {L : List Struc} (hE : EnumComplete n L) (hC : AllChecked lib L) :
    CombOrder lib n := by
  intro G hR hT hO
  obtain ⟨hsq, hdeg, hncol⟩ := hR
  obtain ⟨S, hSL, r, hS, hTS⟩ := hE G hsq hT
  obtain ⟨items, proof, hchk⟩ := hC S hSL
  obtain ⟨m, bases⟩ := S
  simp only at hS
  subst hS
  exact check_sound hchk (relabel G r)
    ⟨relabel_squarefree r hsq, relabel_minDeg r hdeg, relabel_not_colourable r hncol⟩ hTS
    (relabel_obsFree r hO)


end SkyLadder
