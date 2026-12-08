import LO_T2O_Statement

/-!
# Lemma S9: Global Test (`T2OGlobalTestStatement`)

Proves `LiebOxford.Blueprint.T2O.LO.globalTest : T2OGlobalTestStatement` (Lemma S9 of the
Supplemental Material). A small Euler deficit `oEulerDeficit h < oTau * raw.power h` bounds the
scalar deficit `Δ_B(99/100)` via concavity of `φ = B^{3/2}`, and comparing the centred second
difference of `B` against that of `u^{2/3}` at `s = 99/100`, `d = 9/1000` forces
`(99 / 100) * raw.power h ≤ ∫ y, raw.q h u y ^ 4 ∂ν` for every `u ∈ oWindow`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Gradient BigOperators
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2
open LiebOxford.Blueprint.T2O

namespace LiebOxford.Blueprint.T2O.LO

noncomputable section

local notation "ν" => Units.raw.space
local notation "du" => (volume.restrict (Ioo (0 : ℝ) 1))

/-- Elementary inequality `(1 - t) / 2 ≤ (3 / 2) * (bulkLaw t + bulkLaw t ^ 2)` on `(0, 1)`. -/
private lemma bulkLaw_quad_ge_linear {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) / 2 ≤ (3 / 2) * (bulkLaw t + bulkLaw t ^ 2) := by
  have ht0 : 0 < t := ht.1
  set z : ℝ := t ^ (1 / 3 : ℝ)
  have hz0 : 0 < z := Real.rpow_pos_of_pos ht0 _
  have hz3 : z ^ 3 = t := OneSided.C.rpow_third_cube ht0.le
  have hz_m2 : t ^ (-(2 / 3 : ℝ)) = (z ^ 2)⁻¹ := by
    rw [Real.rpow_neg ht0.le]
    congr 1
    simpa [z] using (OneSided.C.rpow_third_pow ht0.le 2).symm
  have hbulk : bulkLaw t = ((z ^ 2)⁻¹ - 1) / 2 := by
    unfold bulkLaw
    rw [ite_eq_left (show 0 < t ∧ t < 1 from ht), hz_m2]
  rw [hbulk, ← hz3]
  have hpoly : 0 ≤ (1 - z) ^ 2 * (3 + 6 * z + 9 * z ^ 2 + 12 * z ^ 3 + 8 * z ^ 4 + 4 * z ^ 5) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hfac : (1 - z) ^ 2 * (3 + 6 * z + 9 * z ^ 2 + 12 * z ^ 3 + 8 * z ^ 4 + 4 * z ^ 5) =
      3 - 7 * z ^ 4 + 4 * z ^ 7 := by ring
  have hnum : 7 * z ^ 4 - 4 * z ^ 7 ≤ 3 := by linarith
  have hz4_pos : 0 < z ^ 4 := pow_pos hz0 4
  have hrew : (3 / 2 : ℝ) * (((z ^ 2)⁻¹ - 1) / 2 + (((z ^ 2)⁻¹ - 1) / 2) ^ 2) - (1 - z ^ 3) / 2 =
      (3 - 7 * z ^ 4 + 4 * z ^ 7) / (8 * z ^ 4) := by
    field_simp [hz0.ne']
    ring
  have hdiff : 0 ≤ (3 - 7 * z ^ 4 + 4 * z ^ 7) / (8 * z ^ 4) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- Second-difference lower bound for `u ↦ u^{2/3}` at `s = 99/100`, `d = 9/1000`. -/
private lemma rpow_two_thirds_second_diff :
    let s : ℝ := 99 / 100
    let d : ℝ := 9 / 1000
    (2 / 9 : ℝ) * d ^ 2 ≤ 2 * s ^ (2 / 3 : ℝ) - (s - d) ^ (2 / 3 : ℝ) - (s + d) ^ (2 / 3 : ℝ) := by
  dsimp only
  set s : ℝ := 99 / 100
  set d : ℝ := 9 / 1000
  let G : ℝ → ℝ := fun x => x ^ (2 / 3 : ℝ) + (1 / 9 : ℝ) * x ^ 2
  let G' : ℝ → ℝ := fun x => (2 / 3 : ℝ) * x ^ (-(1 / 3 : ℝ)) + (2 / 9 : ℝ) * x
  let G'' : ℝ → ℝ := fun x => -(2 / 9 : ℝ) * x ^ (-(4 / 3 : ℝ)) + 2 / 9
  have hG_deriv : ∀ x ∈ Icc (s - d) (s + d), HasDerivAt G (G' x) x := by
    intro x hx
    have hx0 : 0 < x := by dsimp [s, d] at hx; linarith [hx.1]
    have h1 := Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl hx0.ne')
    have h2 := ((hasDerivAt_pow 2 x).const_mul (1 / 9 : ℝ))
    exact (h1.add h2).congr_deriv (by
      dsimp [G']
      rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num, pow_one]
      ring)
  have hG'_deriv : ∀ x ∈ Icc (s - d) (s + d), HasDerivAt G' (G'' x) x := by
    intro x hx
    have hx0 : 0 < x := by dsimp [s, d] at hx; linarith [hx.1]
    have h1 := (Real.hasDerivAt_rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hx0.ne')).const_mul (2 / 3 : ℝ)
    have h2 := (hasDerivAt_id x).const_mul (2 / 9 : ℝ)
    exact (h1.add h2).congr_deriv (by
      dsimp [G'']
      rw [show -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) by norm_num]
      ring)
  have hG''_nonpos : ∀ x ∈ Icc (s - d) (s + d), G'' x ≤ 0 := by
    intro x hx
    have hx0 : 0 < x := by dsimp [s, d] at hx; linarith [hx.1]
    have hx1 : x ≤ 1 := by dsimp [s, d] at hx; linarith [hx.2]
    have hrpow_le : x ^ (4 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by norm_num)
    have hrpow_ge : 1 ≤ x ^ (-(4 / 3 : ℝ)) := by
      rw [Real.rpow_neg hx0.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hx0 _)).mpr hrpow_le
    dsimp [G'']
    linarith
  have hnegG'_mono : MonotoneOn (fun x => -G' x) (Icc (s - d) (s + d)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (s - d) (s + d)) ?_ ?_ ?_
    · exact fun x hx => (hG'_deriv x hx).neg.continuousAt.continuousWithinAt
    · exact fun x hx => (hG'_deriv x (interior_subset hx)).neg.differentiableAt.differentiableWithinAt
    · intro x hx
      change 0 ≤ deriv (-G') x
      rw [(hG'_deriv x (interior_subset hx)).neg.deriv]
      linarith [hG''_nonpos x (interior_subset hx)]
  let K : ℝ → ℝ := fun t => 2 * G s - G (s - t) - G (s + t)
  have hK_deriv : ∀ t ∈ Icc (0 : ℝ) d, HasDerivAt K (G' (s - t) - G' (s + t)) t := by
    intro t ht
    have hm : s - t ∈ Icc (s - d) (s + d) := ⟨by linarith [ht.2], by dsimp [d] at ht ⊢; linarith [ht.1]⟩
    have hp : s + t ∈ Icc (s - d) (s + d) := ⟨by dsimp [d] at ht ⊢; linarith [ht.1], by linarith [ht.2]⟩
    have hd_sub : HasDerivAt (fun τ => G (s - τ)) (-G' (s - t)) t := by
      have hcomp := (hG_deriv (s - t) hm).comp t ((hasDerivAt_const t s).sub (hasDerivAt_id t))
      exact hcomp.congr_deriv (by ring)
    have hd_add : HasDerivAt (fun τ => G (s + τ)) (G' (s + t)) t := by
      have hcomp := (hG_deriv (s + t) hp).comp t ((hasDerivAt_id t).const_add s)
      exact hcomp.congr_deriv (by ring)
    exact (((hasDerivAt_const t (2 * G s)).sub hd_sub).sub hd_add).congr_deriv (by ring)
  have hK_mono : MonotoneOn K (Icc (0 : ℝ) d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) d) ?_ ?_ ?_
    · exact fun t ht => (hK_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hK_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) d := interior_subset ht
      rw [(hK_deriv t ht').deriv]
      have hm : s - t ∈ Icc (s - d) (s + d) := ⟨by linarith [ht'.2], by dsimp [d]; linarith [ht'.1]⟩
      have hp : s + t ∈ Icc (s - d) (s + d) := ⟨by dsimp [d]; linarith [ht'.1], by linarith [ht'.2]⟩
      have hle : -G' (s - t) ≤ -G' (s + t) := hnegG'_mono hm hp (by linarith [ht'.1])
      linarith
  have hK0 : K 0 = 0 := by simp [K]; ring
  have hKd : 0 ≤ K d := hK0 ▸ hK_mono ⟨le_rfl, by dsimp [d]; norm_num⟩ ⟨by dsimp [d]; norm_num, le_rfl⟩ (by dsimp [d]; norm_num)
  have hKd_eq : K d = (2 * s ^ (2 / 3 : ℝ) - (s - d) ^ (2 / 3 : ℝ) - (s + d) ^ (2 / 3 : ℝ)) -
      (2 / 9 : ℝ) * d ^ 2 := by
    dsimp [K, G]
    ring
  linarith

/-- Lemma S9 (`T2OGlobalTestStatement`): a small Euler deficit forces
`∫ q_u⁴ dν ≥ (99/100) I` on the whole charge window `oWindow`. -/
theorem globalTest : T2OGlobalTestStatement := by
  intro h cap decay ht hJ u hu
  have hh := ht.positive
  set I : ℝ := raw.power h
  set B : ℝ → ℝ := raw.B h
  set φ : ℝ → ℝ := raw.phi h
  set Δ : ℝ → ℝ := eulerDeficit h
  set A4 : ℝ → ℝ := fun t => ∫ y, raw.q h t y ^ 4 ∂ν
  set s : ℝ := 99 / 100
  set d : ℝ := 9 / 1000
  -- Extract C0 L7, L11, L4 and T2 L2 reserves.
  obtain ⟨_, _, _, _, _, _, _, _, hB_cd2, _, _, _, hB_pos_all⟩ := C0.l7 hh
  obtain ⟨_, _, _, hPhiConc, hPhiZero, hPhiPos, _⟩ :=
    C0.Y.l11_of C0.X.l3 C0.X.l3b C0.X.l4 C0.X.l4Substitution C0.X.l5 C0.X.l6 hh
  obtain ⟨hr1_eq, _, _, _, _, _, _, _, _, _, hDefInt, _⟩ := T2.A.reserves ht
  have hI_nonneg : 0 ≤ I := integral_nonneg fun y => Real.rpow_nonneg (hh.pos y).le _
  -- Step 0: Express `oEulerDeficit h` in terms of `eulerDeficit h`.
  have hoDef_eq : oEulerDeficit h = (3 / 2) * ∫ t, (bulkLaw t + bulkLaw t ^ 2) * Δ t ∂du := by
    have hr1 : (3 / 2) * t2LambdaOne * ∫ t, (bulkLaw t + bulkLaw t ^ 2) * Δ t ∂du =
        t2LambdaOne * oEulerDeficit h := hr1_eq
    have hl1 : (t2LambdaOne : ℝ) ≠ 0 := by unfold t2LambdaOne; norm_num
    have hmul : t2LambdaOne * ((3 / 2) * ∫ t, (bulkLaw t + bulkLaw t ^ 2) * Δ t ∂du) =
        t2LambdaOne * oEulerDeficit h := by linarith
    exact (mul_left_cancel₀ hl1 hmul).symm
  -- Step 1: `Δ` is monotone on `(0, ∞)` by concavity of `φ = B^{3/2}` with `φ 0 = 0`.
  have hΔ_mono : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ → Δ t₁ ≤ Δ t₂ := by
    intro t₁ t₂ ht₁ hle
    have ht₂ : 0 < t₂ := ht₁.trans_le hle
    have ha : 0 ≤ t₁ / t₂ := div_nonneg ht₁.le ht₂.le
    have hb : 0 ≤ 1 - t₁ / t₂ := sub_nonneg.mpr ((div_le_one ht₂).mpr hle)
    have hab : t₁ / t₂ + (1 - t₁ / t₂) = 1 := by ring
    have hcomb : (t₁ / t₂) • t₂ + (1 - t₁ / t₂) • (0 : ℝ) = t₁ := by
      simp only [smul_eq_mul, mul_zero, add_zero]
      exact div_mul_cancel₀ t₁ ht₂.ne'
    have hconc := hPhiConc.2 (show t₂ ∈ Ici (0 : ℝ) from ht₂.le) (by simp : (0 : ℝ) ∈ Ici 0) ha hb hab
    rw [hcomb, hPhiZero, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconc
    have hphi_div : φ t₂ / t₂ ≤ φ t₁ / t₁ := by
      rw [div_le_div_iff₀ ht₂ ht₁]
      have hmul := mul_le_mul_of_nonneg_right hconc ht₂.le
      have heq : t₁ / t₂ * φ t₂ * t₂ = φ t₂ * t₁ := by
        field_simp [ht₂.ne']
      linarith
    have hB_div : B t₂ / t₂ ^ (2 / 3 : ℝ) ≤ B t₁ / t₁ ^ (2 / 3 : ℝ) := by
      have hB1_pos : 0 < B t₁ := (hPhiPos t₁ ht₁).1
      have hB2_pos : 0 < B t₂ := (hPhiPos t₂ ht₂).1
      have hphi2_nn : 0 ≤ φ t₂ / t₂ := div_nonneg (hPhiPos t₂ ht₂).2.1.le ht₂.le
      have hpow := Real.rpow_le_rpow hphi2_nn hphi_div (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hsimp : ∀ t : ℝ, 0 < t → 0 < B t → (φ t / t) ^ (2 / 3 : ℝ) = B t / t ^ (2 / 3 : ℝ) := by
        intro t ht0 hBt0
        dsimp [φ, Units.phi]
        rw [Real.div_rpow (Real.rpow_nonneg hBt0.le _) ht0.le,
          ← Real.rpow_mul hBt0.le, show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
      rwa [hsimp t₂ ht₂ hB2_pos, hsimp t₁ ht₁ hB1_pos] at hpow
    have hΔ1_nn : 0 ≤ Δ t₁ := sub_nonneg.mpr (hB_pos_all t₁ ht₁).2.2.2.2.2.2.2.2.2
    have hpow_le : t₁ ^ (2 / 3 : ℝ) ≤ t₂ ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow ht₁.le hle (by norm_num)
    have hdiv_le : Δ t₁ / t₁ ^ (2 / 3 : ℝ) ≤ Δ t₂ / t₂ ^ (2 / 3 : ℝ) := by
      have heq : ∀ t : ℝ, 0 < t → Δ t / t ^ (2 / 3 : ℝ) = I - B t / t ^ (2 / 3 : ℝ) := by
        intro t ht0
        dsimp [Δ, eulerDeficit, I, B]
        have hp : t ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
        field_simp [hp]
      rw [heq t₁ ht₁, heq t₂ ht₂]
      linarith
    have ht1_pos : 0 < t₁ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht₁ _
    have ht2_pos : 0 < t₂ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht₂ _
    calc Δ t₁ = (Δ t₁ / t₁ ^ (2 / 3 : ℝ)) * t₁ ^ (2 / 3 : ℝ) := (div_mul_cancel₀ _ ht1_pos.ne').symm
      _ ≤ (Δ t₂ / t₂ ^ (2 / 3 : ℝ)) * t₂ ^ (2 / 3 : ℝ) :=
          mul_le_mul hdiv_le hpow_le ht1_pos.le (div_nonneg hΔ1_nn ht1_pos.le |>.trans hdiv_le)
      _ = Δ t₂ := div_mul_cancel₀ _ ht2_pos.ne'
  -- Step 2: `Δ s ≤ 80000 * oEulerDeficit h`.
  have hΔs_nn : 0 ≤ Δ s := sub_nonneg.mpr (hB_pos_all s (by dsimp [s]; norm_num)).2.2.2.2.2.2.2.2.2
  have hΔs_le : Δ s ≤ 80000 * oEulerDeficit h := by
    have hsub : Ioo s (s + 1 / 200) ⊆ Ioo (0 : ℝ) 1 := by
      intro t ht
      dsimp [s] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlin_int : IntegrableOn (fun t : ℝ => ((1 - t) / 2) * Δ s) (Ioo s (s + 1 / 200)) volume :=
      ((((continuous_const.sub continuous_id).div_const 2).mul continuous_const).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hfull_int : IntegrableOn (fun t : ℝ => (3 / 2) * ((bulkLaw t + bulkLaw t ^ 2) * Δ t))
        (Ioo (0 : ℝ) 1) volume := hDefInt.const_mul (3 / 2)
    have h1 : (∫ t in Ioo s (s + 1 / 200), ((1 - t) / 2) * Δ s) ≤
        ∫ t in Ioo s (s + 1 / 200), (3 / 2) * ((bulkLaw t + bulkLaw t ^ 2) * Δ t) := by
      refine setIntegral_mono_on hlin_int (hfull_int.mono_set hsub) measurableSet_Ioo fun t ht => ?_
      have hwt := bulkLaw_quad_ge_linear (hsub ht)
      have hΔle := hΔ_mono (by dsimp [s]; norm_num : (0 : ℝ) < s) ht.1.le
      have hlin_nn : 0 ≤ (1 - t) / 2 := by dsimp [s] at ht; linarith [ht.2]
      calc ((1 - t) / 2) * Δ s
          ≤ ((3 / 2) * (bulkLaw t + bulkLaw t ^ 2)) * Δ t :=
            mul_le_mul hwt hΔle hΔs_nn (hlin_nn.trans hwt)
        _ = (3 / 2) * ((bulkLaw t + bulkLaw t ^ 2) * Δ t) := by ring
    have h2 : (∫ t in Ioo s (s + 1 / 200), (3 / 2) * ((bulkLaw t + bulkLaw t ^ 2) * Δ t)) ≤
        oEulerDeficit h := by
      rw [hoDef_eq, ← integral_const_mul]
      rw [← Measure.restrict_restrict_of_subset hsub]
      refine setIntegral_le_integral hfull_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hΔt_nn : 0 ≤ Δ t := sub_nonneg.mpr (hB_pos_all t ht.1).2.2.2.2.2.2.2.2.2
      exact mul_nonneg (by norm_num) (mul_nonneg (add_nonneg (OneSided.S.bulkLaw_nonneg t) (sq_nonneg _)) hΔt_nn)
    have hval : (∫ t in Ioo s (s + 1 / 200), ((1 - t) / 2) * Δ s) = (3 / 160000) * Δ s := by
      rw [integral_mul_const, C0.Z.integral_Ioo_as_interval (by linarith : s ≤ s + 1 / 200)]
      have hF : ∀ t ∈ uIcc s (s + 1 / 200),
          HasDerivAt (fun x : ℝ => (x - x ^ 2 / 2) / 2) ((1 - t) / 2) t := by
        intro t _
        have h := ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).div_const 2
        exact h.congr_deriv (by rw [pow_one]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (((continuous_const.sub continuous_id).div_const 2).intervalIntegrable _ _)]
      dsimp [s]
      norm_num
    have hcomb := h1.trans h2
    rw [hval] at hcomb
    linarith
  -- Step 3: `A4` is antitone on `(0, m)` and `2 * B s - B (s - d) - B (s + d) ≤ (2/9) d^2 A4 u`.
  have hu_le_sd : u ≤ s - d := by
    unfold oWindow oZp at hu
    dsimp [s, d]
    have hu2 := hu.2
    norm_num at hu2 ⊢
    linarith
  have hu_pos : 0 < u := by
    unfold oWindow oZm at hu
    have hu1 := hu.1
    norm_num at hu1 ⊢
    linarith
  have hA4_anti : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ → t₂ < raw.mass h → A4 t₂ ≤ A4 t₁ := by
    intro t₁ t₂ ht₁ hle ht₂m
    have ht₂ : 0 < t₂ := ht₁.trans_le hle
    have h1m : t₁ ∈ Ioo 0 (raw.mass h) := ⟨ht₁, hle.trans_lt ht₂m⟩
    have h2m : t₂ ∈ Ioo 0 (raw.mass h) := ⟨ht₂, ht₂m⟩
    have hint1 : Integrable (fun y => raw.q h t₁ y ^ 4) ν := (hB_pos_all t₁ ht₁).2.2.2.2.1
    have hint2 : Integrable (fun y => raw.q h t₂ y ^ 4) ν := (hB_pos_all t₂ ht₂).2.2.2.2.1
    refine integral_mono hint2 hint1 fun y => ?_
    obtain ⟨_, _, _, hr1_pos, hMr1, _⟩ := (C0.X.l4 hh).2.2.1 t₁ h1m y
    obtain ⟨_, _, _, hr2_pos, hMr2, _⟩ := (C0.X.l4 hh).2.2.1 t₂ h2m y
    have hM_mono := ((C0.X.l4 hh).1 y).1
    have hr_le : raw.r h t₁ y ≤ raw.r h t₂ y := by
      by_contra hnot
      have hgt : raw.r h t₂ y < raw.r h t₁ y := lt_of_not_ge hnot
      have hlt : raw.M h y (raw.r h t₂ y) < raw.M h y (raw.r h t₁ y) :=
        hM_mono hr2_pos hr1_pos hgt
      rw [hMr1, hMr2] at hlt
      linarith
    have hq_le : raw.q h t₂ y ≤ raw.q h t₁ y := by
      unfold Units.q
      rw [ite_eq_left h1m, ite_eq_left h2m]
      exact inv_anti₀ hr1_pos hr_le
    have hq2_nn : 0 ≤ raw.q h t₂ y := by
      unfold Units.q
      rw [ite_eq_left h2m]
      exact inv_nonneg.mpr hr2_pos.le
    exact pow_le_pow_left₀ hq2_nn hq_le 4
  have hB_diff_le : 2 * B s - B (s - d) - B (s + d) ≤ (2 / 9 : ℝ) * d ^ 2 * A4 u := by
    let F : ℝ → ℝ := fun x => B x + (1 / 9 : ℝ) * A4 u * x ^ 2
    let F' : ℝ → ℝ := fun x => deriv B x + (2 / 9 : ℝ) * A4 u * x
    have hF_deriv : ∀ x ∈ Icc (s - d) (s + d), HasDerivAt F (F' x) x := by
      intro x hx
      have hx0 : 0 < x := by dsimp [s, d] at hx; linarith [hx.1]
      have hBd : HasDerivAt B (deriv B x) x :=
        ((hB_cd2.differentiableOn (by norm_num) x hx0).differentiableAt (Ioi_mem_nhds hx0)).hasDerivAt
      have hsq : HasDerivAt (fun τ => (1 / 9 : ℝ) * A4 u * τ ^ 2) ((2 / 9 : ℝ) * A4 u * x) x :=
        ((hasDerivAt_pow 2 x).const_mul ((1 / 9 : ℝ) * A4 u)).congr_deriv
          (by rw [pow_one]; ring)
      exact hBd.add hsq
    have hF'_deriv : ∀ x ∈ Icc (s - d) (s + d), HasDerivAt F' ((2 / 9 : ℝ) * (A4 u - A4 x)) x := by
      intro x hx
      have hx0 : 0 < x := by dsimp [s, d] at hx; linarith [hx.1]
      have hddB : HasDerivAt (deriv B) ((-2 / 9 : ℝ) * A4 x) x :=
        (hB_pos_all x hx0).2.2.2.2.2.2.2.1
      have hlin : HasDerivAt (fun τ => (2 / 9 : ℝ) * A4 u * τ) ((2 / 9 : ℝ) * A4 u) x :=
        ((hasDerivAt_id x).const_mul ((2 / 9 : ℝ) * A4 u)).congr_deriv (by ring)
      exact (hddB.add hlin).congr_deriv (by ring)
    have hF'_mono : MonotoneOn F' (Icc (s - d) (s + d)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (s - d) (s + d)) ?_ ?_ ?_
      · exact fun x hx => (hF'_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hF'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Icc (s - d) (s + d) := interior_subset hx
        rw [(hF'_deriv x hx').deriv]
        have hx_lt_1 : x < 1 := by dsimp [s, d] at hx'; linarith [hx'.2]
        have hle := hA4_anti hu_pos (hu_le_sd.trans hx'.1) (hx_lt_1.trans_le ht.mass_ge_one)
        linarith
    let H : ℝ → ℝ := fun t => F (s + t) + F (s - t) - 2 * F s
    have hH_deriv : ∀ t ∈ Icc (0 : ℝ) d, HasDerivAt H (F' (s + t) - F' (s - t)) t := by
      intro t ht
      have hm : s - t ∈ Icc (s - d) (s + d) := ⟨by linarith [ht.2], by dsimp [d]; linarith [ht.1]⟩
      have hp : s + t ∈ Icc (s - d) (s + d) := ⟨by dsimp [d]; linarith [ht.1], by linarith [ht.2]⟩
      have hd_add : HasDerivAt (fun τ => F (s + τ)) (F' (s + t)) t :=
        ((hF_deriv (s + t) hp).comp t ((hasDerivAt_id t).const_add s)).congr_deriv (by ring)
      have hd_sub : HasDerivAt (fun τ => F (s - τ)) (-F' (s - t)) t :=
        ((hF_deriv (s - t) hm).comp t ((hasDerivAt_const t s).sub (hasDerivAt_id t))).congr_deriv (by ring)
      exact ((hd_add.add hd_sub).sub (hasDerivAt_const t (2 * F s))).congr_deriv (by ring)
    have hH_mono : MonotoneOn H (Icc (0 : ℝ) d) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) d) ?_ ?_ ?_
      · exact fun t ht => (hH_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hH_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Icc (0 : ℝ) d := interior_subset ht
        rw [(hH_deriv t ht').deriv]
        have hm : s - t ∈ Icc (s - d) (s + d) := ⟨by linarith [ht'.2], by dsimp [d]; linarith [ht'.1]⟩
        have hp : s + t ∈ Icc (s - d) (s + d) := ⟨by dsimp [d]; linarith [ht'.1], by linarith [ht'.2]⟩
        linarith [hF'_mono hm hp (by linarith [ht'.1])]
    have hH0 : H 0 = 0 := by simp [H]; ring
    have hHd : 0 ≤ H d := hH0 ▸ hH_mono ⟨le_rfl, by dsimp [d]; norm_num⟩ ⟨by dsimp [d]; norm_num, le_rfl⟩ (by dsimp [d]; norm_num)
    have hHd_eq : H d = (2 / 9 : ℝ) * d ^ 2 * A4 u - (2 * B s - B (s - d) - B (s + d)) := by
      dsimp [H, F]
      ring
    linarith
  -- Step 4 & 5: Combine with `rpow_two_thirds_second_diff` and `oEulerDeficit h < oTau * I`.
  have hsd_pos : 0 < s - d := by dsimp [s, d]; norm_num
  have hsp_pos : 0 < s + d := by dsimp [s, d]; norm_num
  have hBm : B (s - d) ≤ I * (s - d) ^ (2 / 3 : ℝ) := (hB_pos_all (s - d) hsd_pos).2.2.2.2.2.2.2.2.2
  have hBp : B (s + d) ≤ I * (s + d) ^ (2 / 3 : ℝ) := (hB_pos_all (s + d) hsp_pos).2.2.2.2.2.2.2.2.2
  have hΔs_def : Δ s = I * s ^ (2 / 3 : ℝ) - B s := rfl
  have hpow_diff : (2 / 9 : ℝ) * d ^ 2 * I ≤
      2 * (I * s ^ (2 / 3 : ℝ)) - I * (s - d) ^ (2 / 3 : ℝ) - I * (s + d) ^ (2 / 3 : ℝ) := by
    have h0 : (2 / 9 : ℝ) * d ^ 2 ≤
        2 * s ^ (2 / 3 : ℝ) - (s - d) ^ (2 / 3 : ℝ) - (s + d) ^ (2 / 3 : ℝ) :=
      rpow_two_thirds_second_diff
    have h1 := mul_le_mul_of_nonneg_right h0 hI_nonneg
    linarith
  have hB_diff_ge : (2 / 9 : ℝ) * d ^ 2 * I - 2 * Δ s ≤ 2 * B s - B (s - d) - B (s + d) := by
    linarith [hpow_diff, hBm, hBp, hΔs_def]
  have hcombine : (2 / 9 : ℝ) * d ^ 2 * I ≤ (2 / 9 : ℝ) * d ^ 2 * A4 u + 2 * Δ s := by
    linarith [hB_diff_ge, hB_diff_le]
  have htau : oTau = 1 / 10 ^ 12 := rfl
  rw [htau] at hJ
  have hd_val : (2 / 9 : ℝ) * d ^ 2 = 18 / 10 ^ 6 := by dsimp [d]; norm_num
  rw [hd_val] at hcombine
  change (99 / 100 : ℝ) * I ≤ A4 u
  linarith [hcombine, hΔs_le, hJ, hI_nonneg]

end

end LiebOxford.Blueprint.T2O.LO

#print axioms LiebOxford.Blueprint.T2O.LO.globalTest
