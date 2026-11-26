/-
Soundness of obstruction certificates: `obsCheck H c = true → ¬ WeakEmb H`.

Given a weak embedding `φ` of `H`:
1. rotate and rescale so that the base triangle sits on `e₁ e₂ e₃` (an orthonormal basis and its
   coordinate isometry);
2. every other vertex is a nonzero multiple of its plan vector evaluated at the point `xOf φ`
   (free vertices by the projective case split, cross vertices by `common_perp`);
3. so all edge polynomials vanish at that point and every placed pair has `|ψu × ψw|² > 0`;
4. each derivation step then forces its `hⱼ` to vanish, until a nonzero constant does: contradiction.
-/
import SkyLadder.PolySound
import SkyLadder.Geometry
import SkyLadder.Reduction

namespace SkyLadder
open Poly

noncomputable section

/-- The conditions of a weak embedding of `H` by `φ`. -/
def Props (H : Obs) (φ : ℕ → V3) : Prop :=
  (∀ i j, i < H.m → j < H.m → i ≠ j → NonPar (φ i) (φ j)) ∧ ∀ e ∈ H.edges, Orth (φ e.1) (φ e.2)

theorem nonpar_smul {x y : V3} {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (h : NonPar x y) :
    NonPar (s • x) (t • y) := by
  unfold NonPar at *
  rw [LinearIndependent.pair_iff] at *
  intro a b hab
  have := h (a * s) (b * t) (by rw [mul_smul, mul_smul]; exact hab)
  exact ⟨(mul_eq_zero.1 this.1).resolve_right hs, (mul_eq_zero.1 this.2).resolve_right ht⟩

theorem orth_smul {x y : V3} (s t : ℝ) (h : Orth x y) : Orth (s • x) (t • y) := by
  unfold Orth at *; rw [real_inner_smul_left, real_inner_smul_right, h]; ring

theorem unsmul {x y : V3} {t : ℝ} (ht : t ≠ 0) (h : x = t • y) : y = t⁻¹ • x := by
  rw [h, smul_smul, inv_mul_cancel₀ ht, one_smul]

theorem props_scale {H : Obs} {φ ψ : ℕ → V3} (h : Props H φ)
    (hs : ∀ i, ∃ t : ℝ, t ≠ 0 ∧ ψ i = t • φ i) : Props H ψ := by
  refine ⟨fun i j hi hj hij => ?_, fun e he => ?_⟩
  · obtain ⟨s, hs0, hsi⟩ := hs i; obtain ⟨t, ht0, htj⟩ := hs j
    rw [hsi, htj]; exact nonpar_smul hs0 ht0 (h.1 i j hi hj hij)
  · obtain ⟨s, -, hsi⟩ := hs e.1; obtain ⟨t, -, htj⟩ := hs e.2
    rw [hsi, htj]; exact orth_smul s t (h.2 e he)

theorem props_isometry {H : Obs} {φ : ℕ → V3} (L : V3 ≃ₗᵢ[ℝ] V3) (h : Props H φ) :
    Props H (fun i => L (φ i)) := by
  refine ⟨fun i j hi hj hij => ?_, fun e he => ?_⟩
  · have := (h.1 i j hi hj hij).map' L.toLinearEquiv.toLinearMap L.toLinearEquiv.ker
    have e : (⇑L.toLinearEquiv.toLinearMap ∘ ![φ i, φ j]) = ![L (φ i), L (φ j)] := by
      funext k; fin_cases k <;> rfl
    unfold NonPar; rw [← e]; exact this
  · unfold Orth; rw [LinearIsometryEquiv.inner_map_map]; exact h.2 e he

theorem orth_of_hasEdge {H : Obs} {φ : ℕ → V3} (h : Props H φ) {u v : ℕ}
    (he : hasEdge H u v = true) : Orth (φ u) (φ v) := by
  unfold hasEdge at he; rw [List.any_eq_true] at he
  obtain ⟨e, hmem, hc⟩ := he
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.2 e hmem
  · exact orth_comm.1 (h.2 e hmem)

theorem props_nz {H : Obs} {φ : ℕ → V3} (h : Props H φ) {a b : ℕ} (ha : a < H.m) (hb : b < H.m)
    (hab : a ≠ b) : ∀ i, i < H.m → φ i ≠ 0 := by
  intro i hi
  by_cases hia : i = a
  · subst hia; exact nonpar_ne_zero (h.1 i b hi hb hab)
  · exact nonpar_ne_zero (h.1 i a hi ha hia)

/-- Standard basis vectors. -/
def e3 (i : Fin 3) : V3 := EuclideanSpace.single i 1

/-- **Normal form.** A weak embedding can be rotated and rescaled to put a triangle on `e₁ e₂ e₃`. -/
theorem normalize {H : Obs} {φ : ℕ → V3} (h : Props H φ) {a b c : ℕ} (ha : a < H.m) (hb : b < H.m)
    (hc : c < H.m) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (eab : hasEdge H a b = true)
    (ebc : hasEdge H b c = true) (eac : hasEdge H a c = true) :
    ∃ φ1, Props H φ1 ∧ φ1 a = e3 0 ∧ φ1 b = e3 1 ∧ φ1 c = e3 2 := by
  have nz := props_nz h ha hb hab
  have nn : ∀ i, i < H.m → ‖φ i‖ ≠ 0 := fun i hi => norm_ne_zero_iff.2 (nz i hi)
  set v : Fin 3 → V3 := ![‖φ a‖⁻¹ • φ a, ‖φ b‖⁻¹ • φ b, ‖φ c‖⁻¹ • φ c] with hvdef
  have hn : ∀ i, i < H.m → inner ℝ (‖φ i‖⁻¹ • φ i) (‖φ i‖⁻¹ • φ i) = 1 := by
    intro i hi
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have := nn i hi; field_simp
  have ho : ∀ i j, Orth (φ i) (φ j) → inner ℝ (‖φ i‖⁻¹ • φ i) (‖φ j‖⁻¹ • φ j) = 0 := by
    intro i j hij; rw [real_inner_smul_left, real_inner_smul_right, hij]; ring
  have hn1 : ∀ i, i < H.m → ‖‖φ i‖⁻¹ • φ i‖ = 1 := by
    intro i hi; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (nn i hi)]
  have oab := orth_of_hasEdge h eab; have obc := orth_of_hasEdge h ebc
  have oac := orth_of_hasEdge h eac
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, hn a ha, hn b hb, hn c hc, hn1 a ha, hn1 b hb, hn1 c hc, ho _ _ oab, ho _ _ obc, ho _ _ oac,
        ho _ _ (orth_comm.1 oab), ho _ _ (orth_comm.1 obc), ho _ _ (orth_comm.1 oac)]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ V3 := by simp
  let B := (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis (by simpa using hon)
  have hB : ∀ i, B i = v i := by intro i; simp [B]
  let L : V3 ≃ₗᵢ[ℝ] V3 := B.repr
  have key : ∀ (k : Fin 3) (j : ℕ), v k = ‖φ j‖⁻¹ • φ j → e3 k = ‖φ j‖⁻¹ • L (φ j) := by
    intro k j hv
    have : L (v k) = e3 k := by rw [← hB]; exact B.repr_self k
    rw [← this, hv, LinearIsometryEquiv.map_smul]
  refine ⟨fun i => if i = a then e3 0 else if i = b then e3 1 else if i = c then e3 2 else L (φ i),
    ?_, by simp, by simp [hab.symm], by simp [hac.symm, hbc.symm]⟩
  apply props_scale (props_isometry L h)
  intro i
  by_cases hia : i = a
  · subst hia
    exact ⟨_, inv_ne_zero (nn i ha), by simpa using key 0 i rfl⟩
  by_cases hib : i = b
  · subst hib
    exact ⟨_, inv_ne_zero (nn i hb), by simpa [hia] using key 1 i rfl⟩
  by_cases hic : i = c
  · subst hic
    exact ⟨_, inv_ne_zero (nn i hc), by simpa [hia, hib] using key 2 i rfl⟩
  exact ⟨1, one_ne_zero, by simp [hia, hib, hic]⟩

/-! ### The projective case split -/

def digOf (w : V3) : ℕ := if w 0 ≠ 0 then 0 else if w 1 ≠ 0 then 1 else 2
def yOf (w : V3) : ℝ := if w 0 ≠ 0 then w 1 / w 0 else 0
def zOf (w : V3) : ℝ := if w 0 ≠ 0 then w 2 / w 0 else if w 1 ≠ 0 then w 2 / w 1 else 0
def xOf (φ : ℕ → V3) (i : ℕ) : ℝ := if i % 2 = 0 then yOf (φ (i / 2)) else zOf (φ (i / 2))

theorem digOf_lt (w : V3) : digOf w < 3 := by unfold digOf; split_ifs <;> omega

theorem tmpl_sound (φ : ℕ → V3) (v : ℕ) (hv : φ v ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ φ v = t • evV (xOf φ) (tmpl (digOf (φ v)) v) := by
  have h0 : xOf φ (2 * v) = yOf (φ v) := by
    simp [xOf, Nat.mul_mod_right, Nat.mul_div_cancel_left v (by norm_num : 0 < 2)]
  have h1 : xOf φ (2 * v + 1) = zOf (φ v) := by
    have e1 : (2 * v + 1) % 2 = 1 := by omega
    have e2 : (2 * v + 1) / 2 = v := by omega
    simp [xOf, e1, e2]
  set w := φ v with hw
  by_cases a0 : w 0 = 0
  · by_cases a1 : w 1 = 0
    · have a2 : w 2 ≠ 0 := by
        intro a2; apply hv; ext i; fin_cases i <;> simp [← hw, a0, a1, a2]
      have hd : digOf w = 2 := by simp [digOf, a0, a1]
      refine ⟨w 2, a2, ?_⟩
      rw [hd]; ext i; fin_cases i <;> simp [tmpl, evV, a0, a1]
    · have hd : digOf w = 1 := by simp [digOf, a0, a1]
      refine ⟨w 1, a1, ?_⟩
      rw [hd]; ext i; fin_cases i <;> simp [tmpl, evV, a0, h1, zOf, a1] <;> field_simp
  · have hd : digOf w = 0 := by simp [digOf, a0]
    refine ⟨w 0, a0, ?_⟩
    rw [hd]; ext i; fin_cases i <;> simp [tmpl, evV, h0, h1, yOf, zOf, a0] <;> field_simp

/-! ### Placing the plan -/

def Inv (H : Obs) (φ : ℕ → V3) (x : ℕ → ℝ) (env : Env) : Prop :=
  ∀ w, hasKey env w = true → w < H.m ∧ ∃ t : ℝ, t ≠ 0 ∧ φ w = t • evV x (look env w)

theorem look_cons_self (v : ℕ) (P : PVec) (env : Env) : look ((v, P) :: env) v = P := by
  simp [look, List.find?]

theorem look_cons_ne {v w : ℕ} (P : PVec) (env : Env) (h : w ≠ v) : look ((v, P) :: env) w = look env w := by
  have : (v == w) = false := by simpa using Ne.symm h
  simp [look, List.find?, this]

theorem hasKey_cons {v w : ℕ} {P : PVec} {env : Env} :
    hasKey ((v, P) :: env) w = true ↔ v = w ∨ hasKey env w = true := by
  simp [hasKey]

theorem look_of_not_hasKey {env : Env} {w : ℕ} (h : hasKey env w = false) : look env w = PVec.zero := by
  unfold look
  have : env.find? (fun e => e.1 == w) = none := by
    rw [List.find?_eq_none]; intro e he; unfold hasKey at h
    simp only [List.any_eq_false, beq_iff_eq] at h
    simpa using h e he
  rw [this]

theorem inv_cons {H : Obs} {φ : ℕ → V3} {x : ℕ → ℝ} {env : Env} {v : ℕ} {P : PVec}
    (hI : Inv H φ x env) (hv : v < H.m) (hP : ∃ t : ℝ, t ≠ 0 ∧ φ v = t • evV x P) :
    Inv H φ x ((v, P) :: env) := by
  intro w hw
  by_cases hwv : w = v
  · subst hwv; exact ⟨hv, by rw [look_cons_self]; exact hP⟩
  · rw [hasKey_cons] at hw
    have hw' : hasKey env w = true := hw.resolve_left (Ne.symm hwv)
    rw [look_cons_ne P env hwv]; exact hI w hw'

theorem nonpar_of_inv {H : Obs} {φ : ℕ → V3} {x : ℕ → ℝ} {env : Env} (hP : Props H φ)
    (hI : Inv H φ x env) {u w : ℕ} (hu : hasKey env u = true) (hw : hasKey env w = true) (huw : u ≠ w) :
    NonPar (evV x (look env u)) (evV x (look env w)) := by
  obtain ⟨hum, s, hs, hsu⟩ := hI u hu; obtain ⟨hwm, t, ht, htw⟩ := hI w hw
  rw [unsmul hs hsu, unsmul ht htw]
  exact nonpar_smul (inv_ne_zero hs) (inv_ne_zero ht) (hP.1 u w hum hwm huw)

theorem cross_sound {H : Obs} {φ : ℕ → V3} {x : ℕ → ℝ} {env : Env} (hP : Props H φ)
    (nz : ∀ i, i < H.m → φ i ≠ 0) (hI : Inv H φ x env) {v p q : ℕ} (hv : v < H.m)
    (hp : hasKey env p = true) (hq : hasKey env q = true) (hpq : p ≠ q)
    (ep : hasEdge H v p = true) (eq : hasEdge H v q = true) :
    ∃ t : ℝ, t ≠ 0 ∧ φ v = t • evV x (PVec.cross (look env p) (look env q)) := by
  obtain ⟨-, s, hs, hsp⟩ := hI p hp; obtain ⟨-, s', hs', hsq⟩ := hI q hq
  set P := evV x (look env p); set Q := evV x (look env q)
  have hPQ : NonPar P Q := nonpar_of_inv hP hI hp hq hpq
  have hvP : Orth P (φ v) := by
    have := orth_smul s⁻¹ 1 (orth_comm.1 (orth_of_hasEdge hP ep))
    rwa [one_smul, ← unsmul hs hsp] at this
  have hvQ : Orth Q (φ v) := by
    have := orth_smul s'⁻¹ 1 (orth_comm.1 (orth_of_hasEdge hP eq))
    rwa [one_smul, ← unsmul hs' hsq] at this
  rw [evV_cross]
  have hnp := common_perp hPQ hvP hvQ (inner_cr_left P Q) (inner_cr_right P Q)
  have hcr := cr_ne_zero hPQ
  have : ¬ NonPar (cr P Q) (φ v) := fun h => hnp (nonpar_symm h)
  unfold NonPar at this
  rw [LinearIndependent.pair_iff' hcr] at this
  push_neg at this
  obtain ⟨t, ht⟩ := this
  refine ⟨t, ?_, ht.symm⟩
  rintro rfl; rw [zero_smul] at ht; exact nz v hv ht.symm

theorem lookD_map (f : ℕ → ℕ) : ∀ (fv : List ℕ) (v : ℕ), v ∈ fv → lookD (fv.map fun u => (u, f u)) v = f v
  | [], v, h => by simp at h
  | u :: r, v, h => by
    by_cases huv : u = v
    · subst huv; simp [lookD, List.find?]
    · have hr : v ∈ r := by simpa [Ne.symm huv] using h
      have ih := lookD_map f r v hr
      have : (u == v) = false := by simpa using huv
      unfold lookD at ih ⊢; simp only [List.map_cons, List.find?, this] at ih ⊢; exact ih

theorem build_sound {H : Obs} {φ : ℕ → V3} {fv : List ℕ} (hP : Props H φ)
    (nz : ∀ i, i < H.m → φ i ≠ 0) :
    ∀ (steps : List PStep) (env env' : Env), (∀ v ∈ freeVerts steps, v ∈ fv) →
      buildChk H (fv.map fun v => (v, digOf (φ v))) steps env = some env' →
      Inv H φ (xOf φ) env → Inv H φ (xOf φ) env'
  | [], env, env', _, hb, hI => by
    simp only [buildChk, Option.some.injEq] at hb; subst hb; exact hI
  | .free v :: r, env, env', hfv, hb, hI => by
    simp only [buildChk] at hb
    split_ifs at hb with hv
    have hvfv : v ∈ fv := hfv v (by simp [freeVerts])
    rw [lookD_map _ fv v hvfv] at hb
    refine build_sound hP nz r _ env' (fun u hu => hfv u (by simp [freeVerts, hu])) hb ?_
    exact inv_cons hI hv (tmpl_sound φ v (nz v hv))
  | .cross v p q :: r, env, env', hfv, hb, hI => by
    simp only [buildChk] at hb
    split_ifs at hb with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨hv, hp⟩, hq⟩, hpq⟩, -⟩, -⟩, ep⟩, eq⟩ := hc
    refine build_sound hP nz r _ env' (fun u hu => hfv u (by simpa [freeVerts] using hu)) hb ?_
    exact inv_cons hI hv (cross_sound hP nz hI hv hp hq hpq ep eq)

/-! ### Derivations -/

theorem getD_vanish {x : ℕ → ℝ} : ∀ (Z : List Poly), (∀ z ∈ Z, evP x z = 0) → ∀ i, evP x (Z.getD i []) = 0
  | [], _, i => by simp
  | z :: Z, hZ, 0 => by simpa using hZ z (by simp)
  | z :: Z, hZ, i + 1 => by
    simpa using getD_vanish Z (fun w hw => hZ w (by simp [hw])) i

theorem sumMults_vanish {x : ℕ → ℝ} (Z : List Poly) (hZ : ∀ z ∈ Z, evP x z = 0) :
    ∀ ms, evP x (sumMults Z ms) = 0
  | [] => rfl
  | (i, m) :: r => by
    simp only [sumMults, evP_add, evP_mul, getD_vanish Z hZ i, sumMults_vanish Z hZ r]; ring

theorem prodPairs_pos {H : Obs} {φ : ℕ → V3} {x : ℕ → ℝ} {env : Env} (hP : Props H φ)
    (hI : Inv H φ x env) : ∀ prs : List (ℕ × ℕ),
      (∀ pr ∈ prs, hasKey env pr.1 = true ∧ hasKey env pr.2 = true ∧ pr.1 ≠ pr.2) →
      0 < evP x (prodPairs env prs)
  | [], _ => by simp [prodPairs]
  | (u, w) :: r, h => by
    simp only [prodPairs, evP_mul]
    obtain ⟨hu, hw, huw⟩ := h (u, w) (by simp)
    exact mul_pos (evP_sqn_pos x (nonpar_of_inv hP hI hu hw huw))
      (prodPairs_pos hP hI r fun pr hpr => h pr (by simp [hpr]))

theorem sumSos_nonneg {x : ℕ → ℝ} : ∀ sos : List (Int × Poly), (∀ t ∈ sos, 0 < t.1) →
    0 ≤ evP x (sumSos sos)
  | [], _ => by simp [sumSos]
  | (s, h) :: r, hs => by
    simp only [sumSos, evP_add, evP_mul, evP_const]
    have h1 : (0 : ℝ) < s := by exact_mod_cast hs (s, h) (by simp)
    have h2 := sumSos_nonneg (x := x) r fun t ht => hs t (by simp [ht])
    have : 0 ≤ (s : ℝ) * (evP x h * evP x h) := mul_nonneg h1.le (mul_self_nonneg _)
    linarith

theorem sumSos_zero {x : ℕ → ℝ} : ∀ sos : List (Int × Poly), (∀ t ∈ sos, 0 < t.1) →
    evP x (sumSos sos) = 0 → ∀ t ∈ sos, evP x t.2 = 0
  | [], _, _ => by simp
  | (s, h) :: r, hs, h0 => by
    simp only [sumSos, evP_add, evP_mul, evP_const] at h0
    have h1 : (0 : ℝ) < s := by exact_mod_cast hs (s, h) (by simp)
    have h2 := sumSos_nonneg (x := x) r fun t ht => hs t (by simp [ht])
    have h3 : 0 ≤ (s : ℝ) * (evP x h * evP x h) := mul_nonneg h1.le (mul_self_nonneg _)
    have e1 : (s : ℝ) * (evP x h * evP x h) = 0 := by linarith
    have e2 : evP x (sumSos r) = 0 := by linarith
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · rcases mul_eq_zero.1 e1 with h' | h'
      · exact absurd h' h1.ne'
      · exact mul_self_eq_zero.1 h'
    · exact sumSos_zero r (fun t ht => hs t (by simp [ht])) e2 t ht

theorem derive_sound {H : Obs} {φ : ℕ → V3} {x : ℕ → ℝ} {env : Env} (hP : Props H φ)
    (hI : Inv H φ x env) : ∀ (steps : List DStep) (Z : List Poly), (∀ z ∈ Z, evP x z = 0) →
      derive env Z steps = true → False
  | [], _, _, h => by simp [derive] at h
  | s :: rest, Z, hZ, h => by
    simp only [derive, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hok, hnext⟩ := h
    simp only [stepOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨hpairs, hsos⟩, hid⟩ := hok
    have e := evP_of_isZero x hid
    rw [evP_sub, evP_mul, sumMults_vanish Z hZ] at e
    have hpos := prodPairs_pos hP hI s.pairs fun pr hpr => by
      have := hpairs pr hpr; simp only [Bool.and_eq_true] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    have hS : evP x (sumSos s.sos) = 0 := by
      rcases mul_eq_zero.1 (by linarith : evP x (prodPairs env s.pairs) * evP x (sumSos s.sos) = 0) with h | h
      · exact absurd h hpos.ne'
      · exact h
    have hh := sumSos_zero s.sos hsos hS
    rcases hnext with hc | hnext
    · rw [List.any_eq_true] at hc
      obtain ⟨t, ht, hc⟩ := hc
      exact evP_of_isNonzeroConst x hc (hh t ht)
    · refine derive_sound hP hI rest _ ?_ hnext
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hZ z hz
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz; exact hh t ht

/-! ### The theorem -/

theorem allDigs_mem (f : ℕ → ℕ) (hf : ∀ v, f v < 3) :
    ∀ fv : List ℕ, fv.map (fun v => (v, f v)) ∈ allDigs fv
  | [] => by simp [allDigs]
  | v :: r => by
    simp only [allDigs, List.map_cons, List.mem_flatMap]
    refine ⟨_, allDigs_mem f hf r, ?_⟩
    have := hf v
    interval_cases (f v) <;> simp

theorem edges_vanish {H : Obs} {φ : ℕ → V3} {x : ℕ → ℝ} {env : Env} (hP : Props H φ)
    (hI : Inv H φ x env) : ∀ z ∈ edgePolys H env, evP x z = 0 := by
  intro z hz
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
  rw [← inner_evV]
  cases hu : hasKey env e.1
  · rw [look_of_not_hasKey hu, evV_zero, inner_zero_left]
  cases hw : hasKey env e.2
  · rw [look_of_not_hasKey hw, evV_zero, inner_zero_right]
  obtain ⟨-, s, hs, hsu⟩ := hI _ hu; obtain ⟨-, t, ht, htw⟩ := hI _ hw
  have := orth_smul s⁻¹ t⁻¹ (hP.2 e he)
  rwa [← unsmul hs hsu, ← unsmul ht htw] at this

theorem evV_e0 (x : ℕ → ℝ) : evV x (Poly.const 1, [], []) = e3 0 := by
  ext i; fin_cases i <;> simp [evV, e3, EuclideanSpace.single_apply]
theorem evV_e1 (x : ℕ → ℝ) : evV x ([], Poly.const 1, []) = e3 1 := by
  ext i; fin_cases i <;> simp [evV, e3, EuclideanSpace.single_apply]
theorem evV_e2 (x : ℕ → ℝ) : evV x ([], [], Poly.const 1) = e3 2 := by
  ext i; fin_cases i <;> simp [evV, e3, EuclideanSpace.single_apply]

/-- **Soundness of obstruction certificates.** -/
theorem obsCheck_sound {H : Obs} {c : ObsCert} (h : obsCheck H c = true) : ¬ WeakEmb H := by
  rintro ⟨φ0, hφ0⟩
  have hP0 : Props H φ0 := hφ0
  simp only [obsCheck, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hbc⟩, hac⟩, eab⟩, ebc⟩, eac⟩, hall⟩ := h
  obtain ⟨φ, hP, hφa, hφb, hφc⟩ := normalize hP0 ha hb hc hab hbc hac eab ebc eac
  have nz := props_nz hP ha hb hab
  set fv := freeVerts c.plan
  obtain ⟨cc, -, hdig, hok⟩ := hall _ (allDigs_mem (fun v => digOf (φ v)) (fun v => digOf_lt _) fv)
  unfold caseOK at hok
  split at hok
  · rename_i env hb'
    rw [hdig] at hb'
    have hI0 : Inv H φ (xOf φ) (baseEnv c) := by
      intro w hw
      simp only [baseEnv, hasKey, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at hw
      rcases hw with rfl | rfl | rfl
      · refine ⟨hc, 1, one_ne_zero, ?_⟩
        rw [baseEnv, look_cons_self, one_smul, evV_e2, hφc]
      · refine ⟨hb, 1, one_ne_zero, ?_⟩
        rw [baseEnv, look_cons_ne _ _ hbc, look_cons_self, one_smul, evV_e1, hφb]
      · refine ⟨ha, 1, one_ne_zero, ?_⟩
        rw [baseEnv, look_cons_ne _ _ hac, look_cons_ne _ _ hab, look_cons_self, one_smul, evV_e0, hφa]
    have hI := build_sound hP nz c.plan _ env (fun v hv => hv) hb' hI0
    exact derive_sound hP hI cc.steps _ (edges_vanish hP hI) hok
  · simp at hok

/-- A library all of whose graphs carry accepted certificates has no weakly embeddable member. -/
theorem lib_sound {lib : Array Obs} (h : ∀ H ∈ lib.toList, ∃ c, obsCheck H c = true) :
    ∀ H ∈ lib.toList, ¬ WeakEmb H := fun H hH => by
  obtain ⟨c, hc⟩ := h H hH; exact obsCheck_sound hc

end

end SkyLadder
