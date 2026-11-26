/-
The fast enumeration check computes exactly `enumCheck`.
-/
import SkyLadder.EnumDefs

namespace SkyLadder

theorem colTL_eq (n : Nat) (l : List (Nat × Nat × Nat)) (a b : Nat) : colTL n (colTab n l) l a b = colB l a b := by
  by_cases h : a < n ∧ b < n
  · rw [colTL, if_pos h]
    obtain ⟨ha, hb⟩ := h
    have hn : 0 < n := by omega
    have hlt : n * a + b < n * n := by
      have : n * a + b < n * a + n := by omega
      have : n * a + n ≤ n * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n ha
      omega
    have hd : (n * a + b) / n = a := by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hb]; simp
    have hm : (n * a + b) % n = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    simp [colTab, Array.getD, hlt, hd, hm]
  · rw [colTL, if_neg h]

theorem colB'_eq (l : List (Nat × Nat × Nat)) (t : Nat × Nat × Nat) (a b : Nat) :
    colB' l t a b = (colB l a b || (a != b && memT t a && memT t b)) := by
  unfold colB' colB
  rw [List.any_cons]
  cases a != b <;> cases memT t a <;> cases memT t b <;> simp

theorem colF_eq (n : Nat) (l : List (Nat × Nat × Nat)) (t : Nat × Nat × Nat) (a b : Nat) :
    colF n (colTab n l) l t a b = colB' l t a b := by
  rw [colF, colTL_eq, colB'_eq]

theorem maybeValidF_eq (n : Nat) (l : List (Nat × Nat × Nat)) (t : Nat × Nat × Nat) :
    maybeValidF n (colTab n l) l t = maybeValid n l t := by
  simp only [maybeValidF, maybeValid, colF_eq, colTL_eq]

theorem levelOKF_eq (n : Nat) (cur next : Array (List (Nat × Nat × Nat))) (ws : Array (Array Wit)) :
    levelOKF n cur next ws = levelOK n cur next ws := by
  simp only [levelOKF, levelOK, maybeValidF_eq]

theorem enumCheckF_eq (n : Nat) (levels : Array (Array (List (Nat × Nat × Nat)))) (wits : Array (Array (Array Wit))) :
    enumCheckF n levels wits = enumCheck n levels wits := by
  simp only [enumCheckF, enumCheck, levelOKF_eq]

theorem structOKF_eq (n : Nat) (cur next : Array (List (Nat × Nat × Nat))) (wsi : Array Wit) (i : Nat) :
    structOKF n cur next wsi i = structOK n cur next wsi i := by
  simp only [structOKF, structOK, maybeValidF_eq]

theorem levelOK_eq_structs (n : Nat) (cur next : Array (List (Nat × Nat × Nat))) (ws : Array (Array Wit)) :
    levelOK n cur next ws = (List.range cur.size).all (fun i => structOK n cur next (ws[i]?.getD #[]) i) := rfl

/-- The streaming checker's obligation: the header conditions plus `structOK` for every structure of
every level (each run of `skycheck enumS` covers the indices `i ≡ part (mod parts)`). -/
theorem enumCheck_of_structs (n : Nat) (levels : Array (Array (List (Nat × Nat × Nat))))
    (wits : Array (Array (Array Wit)))
    (h0 : 0 < levels.size) (h1 : (levels[0]! == #[[]]) = true) (h2 : wits.size = levels.size)
    (hs : ∀ k, k < levels.size → ∀ i, i < levels[k]!.size →
      structOK n levels[k]! (levels[k+1]?.getD #[]) (wits[k]![i]?.getD #[]) i = true) :
    enumCheck n levels wits = true := by
  unfold enumCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    levelOK_eq_structs]
  simp only [beq_iff_eq] at h1
  exact ⟨⟨⟨h0, h1⟩, h2⟩, fun k hk i hi => hs k hk i hi⟩

end SkyLadder
