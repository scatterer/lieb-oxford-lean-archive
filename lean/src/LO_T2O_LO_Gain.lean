import LO_T2O_Statement

/-!
# Proposition S15: Uniform Gain (`T2OGainStatement`)

Proves `LiebOxford.Blueprint.T2O.LO.gain_of : T2OPerChargeStatement → T2OGlobalTestStatement →
T2OGainStatement` (Proposition S15 of the Supplemental Material). Splits on `oEulerDeficit h < oTau * raw.power h`:
if the Euler deficit is large, `oReserveOne h` alone supplies at least `5·10⁻¹⁷ I`; otherwise
Lemma S9 bounds `∫ q_u⁴ ≥ (99/100) I` on `oWindow`, and integrating Lemma S14 against `W(u)` over
`oWindow` yields `oRawDelta * raw.power h ≤ oReserveOne h + oReserveTwo h + meanOverlap h P`.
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

private lemma oWindow_subset_Ioo_one : oWindow ⊆ Ioo (0 : ℝ) 1 := by
  intro u hu
  unfold oWindow oZm oZp at hu
  exact ⟨by norm_num at hu; linarith [hu.1], by norm_num at hu; linarith [hu.2]⟩

private lemma oZm_cube_le_oZp_cube : oZm ^ 3 ≤ oZp ^ 3 := by
  unfold oZm oZp; norm_num

private lemma zero_notMem_uIcc_oWindow : (0 : ℝ) ∉ uIcc (oZm ^ 3) (oZp ^ 3) := by
  rw [uIcc_of_le oZm_cube_le_oZp_cube]
  intro h
  have h1 := h.1
  unfold oZm at h1
  norm_num at h1

private lemma cube_rpow_div_three {z : ℝ} (hz : 0 < z) (m : ℕ) :
    (z ^ 3) ^ ((m : ℝ) / 3) = z ^ m := by
  rw [← Real.rpow_natCast z 3, ← Real.rpow_mul hz.le,
    show ((3 : ℕ) : ℝ) * ((m : ℝ) / 3) = (m : ℝ) by push_cast; ring,
    Real.rpow_natCast]

private lemma integral_rpow_oWindow (k : ℤ) (m : ℕ) (hm : k + 3 = (m : ℤ)) (hm0 : m ≠ 0) :
    (∫ u in (oZm ^ 3)..(oZp ^ 3), u ^ ((k : ℝ) / 3)) =
      (oZp ^ m - oZm ^ m) / ((m : ℝ) / 3) := by
  have hadd : (k : ℝ) / 3 + 1 = (m : ℝ) / 3 := by
    have hcast : (k : ℝ) + 3 = (m : ℝ) := by exact_mod_cast hm
    linarith
  have hne : (k : ℝ) / 3 ≠ -1 := by
    intro heq
    have hm_zero : (m : ℝ) = 0 := by linarith
    exact hm0 (Nat.cast_eq_zero.mp hm_zero)
  rw [integral_rpow (Or.inr ⟨hne, zero_notMem_uIcc_oWindow⟩), hadd,
    cube_rpow_div_three (by unfold oZp; norm_num) m,
    cube_rpow_div_three (by unfold oZm; norm_num) m]

private lemma rpow_third_pow_eq {u : ℝ} (hu : 0 < u) (n : ℕ) :
    (u ^ (1 / 3 : ℝ)) ^ n = u ^ (((n : ℤ) : ℝ) / 3) := by
  rw [← Real.rpow_natCast (u ^ (1 / 3 : ℝ)) n, ← Real.rpow_mul hu.le]
  congr 1
  push_cast
  ring

private lemma W_rpow_form {u : ℝ} (hu : 0 < u) :
    W u = (6 / 5 : ℝ) * u ^ (((1 : ℤ) : ℝ) / 3) -
          (9 / 4 : ℝ) * u ^ (((2 : ℤ) : ℝ) / 3) +
          (3 / 2 : ℝ) * u ^ (((4 : ℤ) : ℝ) / 3) -
          (9 / 20 : ℝ) * u ^ (((6 : ℤ) : ℝ) / 3) := by
  unfold W
  simp only [rpow_third_pow_eq hu]
  norm_num

private lemma W_mul_factor_rpow_form {u : ℝ} (hu : 0 < u) :
    W u * (1 - 25 / (27 * u)) =
      -(10 / 9 : ℝ) * u ^ (((-2 : ℤ) : ℝ) / 3) +
      (25 / 12 : ℝ) * u ^ (((-1 : ℤ) : ℝ) / 3) -
      (17 / 90 : ℝ) * u ^ (((1 : ℤ) : ℝ) / 3) -
      (9 / 4 : ℝ) * u ^ (((2 : ℤ) : ℝ) / 3) +
      (5 / 12 : ℝ) * u ^ (((3 : ℤ) : ℝ) / 3) +
      (3 / 2 : ℝ) * u ^ (((4 : ℤ) : ℝ) / 3) -
      (9 / 20 : ℝ) * u ^ (((6 : ℤ) : ℝ) / 3) := by
  have hdiv (k : ℤ) : u ^ ((k : ℝ) / 3) / u = u ^ (((k - 3 : ℤ) : ℝ) / 3) := by
    rw [← Real.rpow_sub_one hu.ne']
    congr 1
    push_cast
    ring
  rw [W_rpow_form hu, mul_sub, mul_one]
  have hsplit :
      ((6 / 5 : ℝ) * u ^ (((1 : ℤ) : ℝ) / 3) -
        (9 / 4 : ℝ) * u ^ (((2 : ℤ) : ℝ) / 3) +
        (3 / 2 : ℝ) * u ^ (((4 : ℤ) : ℝ) / 3) -
        (9 / 20 : ℝ) * u ^ (((6 : ℤ) : ℝ) / 3)) * (25 / (27 * u)) =
      (25 / 27 : ℝ) * ((6 / 5 : ℝ) * (u ^ (((1 : ℤ) : ℝ) / 3) / u) -
        (9 / 4 : ℝ) * (u ^ (((2 : ℤ) : ℝ) / 3) / u) +
        (3 / 2 : ℝ) * (u ^ (((4 : ℤ) : ℝ) / 3) / u) -
        (9 / 20 : ℝ) * (u ^ (((6 : ℤ) : ℝ) / 3) / u)) := by
    ring
  rw [hsplit, hdiv 1, hdiv 2, hdiv 4, hdiv 6]
  norm_num
  ring

/-- Upper bound `∫_ℐ W(u) du < 10⁻⁶` by exact integration of rpow monomials. -/
private lemma integral_W_oWindow_lt : (∫ u in oWindow, W u) < 1 / 10 ^ 6 := by
  have hi (k : ℤ) : IntervalIntegrable (fun u : ℝ => u ^ ((k : ℝ) / 3)) volume (oZm ^ 3) (oZp ^ 3) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr zero_notMem_uIcc_oWindow)
  have hcongr : EqOn W
      (fun u => (6 / 5 : ℝ) * u ^ (((1 : ℤ) : ℝ) / 3) -
        (9 / 4 : ℝ) * u ^ (((2 : ℤ) : ℝ) / 3) +
        (3 / 2 : ℝ) * u ^ (((4 : ℤ) : ℝ) / 3) -
        (9 / 20 : ℝ) * u ^ (((6 : ℤ) : ℝ) / 3)) oWindow :=
    fun u hu => W_rpow_form (oWindow_subset_Ioo_one hu).1
  rw [setIntegral_congr_fun (by unfold oWindow; exact measurableSet_Icc) hcongr]
  unfold oWindow
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le oZm_cube_le_oZp_cube]
  rw [intervalIntegral.integral_sub
      ((((hi 1).const_mul _).sub ((hi 2).const_mul _)).add ((hi 4).const_mul _))
      ((hi 6).const_mul _),
    intervalIntegral.integral_add
      (((hi 1).const_mul _).sub ((hi 2).const_mul _))
      ((hi 4).const_mul _),
    intervalIntegral.integral_sub ((hi 1).const_mul _) ((hi 2).const_mul _)]
  simp only [intervalIntegral.integral_const_mul,
    integral_rpow_oWindow 1 4 (by norm_num) (by norm_num),
    integral_rpow_oWindow 2 5 (by norm_num) (by norm_num),
    integral_rpow_oWindow 4 7 (by norm_num) (by norm_num),
    integral_rpow_oWindow 6 9 (by norm_num) (by norm_num)]
  unfold oZm oZp
  norm_num

/-- Lower bound `∫_ℐ W(u) (1 - 25/(27u)) du ≥ 125 / 10¹⁰` (`1.25 · 10⁻⁸`) by exact rpow integration. -/
private lemma integral_W_factor_oWindow_ge :
    (125 / 10 ^ 10 : ℝ) ≤ ∫ u in oWindow, W u * (1 - 25 / (27 * u)) := by
  have hi (k : ℤ) : IntervalIntegrable (fun u : ℝ => u ^ ((k : ℝ) / 3)) volume (oZm ^ 3) (oZp ^ 3) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr zero_notMem_uIcc_oWindow)
  have hcongr : EqOn (fun u => W u * (1 - 25 / (27 * u)))
      (fun u => -(10 / 9 : ℝ) * u ^ (((-2 : ℤ) : ℝ) / 3) +
        (25 / 12 : ℝ) * u ^ (((-1 : ℤ) : ℝ) / 3) -
        (17 / 90 : ℝ) * u ^ (((1 : ℤ) : ℝ) / 3) -
        (9 / 4 : ℝ) * u ^ (((2 : ℤ) : ℝ) / 3) +
        (5 / 12 : ℝ) * u ^ (((3 : ℤ) : ℝ) / 3) +
        (3 / 2 : ℝ) * u ^ (((4 : ℤ) : ℝ) / 3) -
        (9 / 20 : ℝ) * u ^ (((6 : ℤ) : ℝ) / 3)) oWindow :=
    fun u hu => W_mul_factor_rpow_form (oWindow_subset_Ioo_one hu).1
  rw [setIntegral_congr_fun (by unfold oWindow; exact measurableSet_Icc) hcongr]
  unfold oWindow
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le oZm_cube_le_oZp_cube]
  have h1 := ((hi (-2)).const_mul (-(10 / 9 : ℝ))).add ((hi (-1)).const_mul (25 / 12 : ℝ))
  have h2 := h1.sub ((hi 1).const_mul (17 / 90 : ℝ))
  have h3 := h2.sub ((hi 2).const_mul (9 / 4 : ℝ))
  have h4 := h3.add ((hi 3).const_mul (5 / 12 : ℝ))
  have h5 := h4.add ((hi 4).const_mul (3 / 2 : ℝ))
  rw [intervalIntegral.integral_sub h5 ((hi 6).const_mul _),
    intervalIntegral.integral_add h4 ((hi 4).const_mul _),
    intervalIntegral.integral_add h3 ((hi 3).const_mul _),
    intervalIntegral.integral_sub h2 ((hi 2).const_mul _),
    intervalIntegral.integral_sub h1 ((hi 1).const_mul _),
    intervalIntegral.integral_add ((hi (-2)).const_mul _) ((hi (-1)).const_mul _)]
  simp only [intervalIntegral.integral_const_mul,
    integral_rpow_oWindow (-2) 1 (by norm_num) (by norm_num),
    integral_rpow_oWindow (-1) 2 (by norm_num) (by norm_num),
    integral_rpow_oWindow 1 4 (by norm_num) (by norm_num),
    integral_rpow_oWindow 2 5 (by norm_num) (by norm_num),
    integral_rpow_oWindow 3 6 (by norm_num) (by norm_num),
    integral_rpow_oWindow 4 7 (by norm_num) (by norm_num),
    integral_rpow_oWindow 6 9 (by norm_num) (by norm_num)]
  unfold oZm oZp
  norm_num

/-- Uniform upper bound `oCL u ≤ 15 · 10¹⁸` on `oWindow`. -/
private lemma oCL_le_on_oWindow {u : ℝ} (hu : u ∈ oWindow) : oCL u ≤ 15 * 10 ^ 18 := by
  have hu01 : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (oWindow_subset_Ioo_one hu)
  have hu0 : 0 < u := (oWindow_subset_Ioo_one hu).1
  have hF := C0.Z.l13Law.2.2.2.2.2.1 u hu01
  set z : ℝ := u ^ (1 / 3 : ℝ)
  have hz3 : z ^ 3 = u := OneSided.C.rpow_third_cube hu0.le
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hu0 _
  have hz_le : z ≤ oZp := by
    have hr := Real.rpow_le_rpow hu0.le hu.2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hozp : (oZp ^ 3) ^ (1 / 3 : ℝ) = oZp := by
      have hp : 0 ≤ oZp := by unfold oZp; norm_num
      rw [← Real.rpow_natCast oZp 3, ← Real.rpow_mul hp]
      norm_num
    rwa [hozp] at hr
  have hgap_ge : (1 - oZp) ^ 2 ≤ oGap u := by
    have hgap_eq : oGap u = (1 - z) ^ 2 * ((2 + z) / 2) := by
      unfold oGap
      rw [hF, ← hz3]
      ring
    rw [hgap_eq]
    have h1z : 1 - oZp ≤ 1 - z := by linarith
    have h1zp_pos : 0 < 1 - oZp := by unfold oZp; norm_num
    have hsq : (1 - oZp) ^ 2 ≤ (1 - z) ^ 2 := pow_le_pow_left₀ h1zp_pos.le h1z 2
    have hfac : 1 ≤ (2 + z) / 2 := by linarith
    calc (1 - oZp) ^ 2 ≤ (1 - z) ^ 2 := hsq
      _ = (1 - z) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (1 - z) ^ 2 * ((2 + z) / 2) := mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
  have hgap_pos : 0 < (1 - oZp) ^ 2 := by unfold oZp; norm_num
  have hgap_sq : ((1 - oZp) ^ 2) ^ 2 ≤ oGap u ^ 2 := pow_le_pow_left₀ hgap_pos.le hgap_ge 2
  have hPack_pos : 0 < oPackConst := by unfold oPackConst oBeta oEll; norm_num
  have hCL_le : oCL u ≤ 6 * oPackConst / ((1 - oZp) ^ 2) ^ 2 := by
    unfold oCL
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hgap_sq
  have hrat : (1 + oBeta) ^ 7 / (1 - oBeta) ^ 3 ≤ 6 / 5 := by unfold oBeta; norm_num
  have hPack_le : oPackConst ≤ (3 / 2 : ℝ) ^ 3 * (6 / 5 : ℝ) / oEll ^ 3 := by
    unfold oPackConst
    have heq : (3 / 2 : ℝ) ^ 3 * (1 + oBeta) ^ 7 / (oEll ^ 3 * (1 - oBeta) ^ 3) =
        ((3 / 2 : ℝ) ^ 3 / oEll ^ 3) * ((1 + oBeta) ^ 7 / (1 - oBeta) ^ 3) :=
      mul_div_mul_comm _ _ _ _
    rw [heq]
    have hcoeff_nn : 0 ≤ (3 / 2 : ℝ) ^ 3 / oEll ^ 3 := by unfold oEll; norm_num
    calc ((3 / 2 : ℝ) ^ 3 / oEll ^ 3) * ((1 + oBeta) ^ 7 / (1 - oBeta) ^ 3)
        ≤ ((3 / 2 : ℝ) ^ 3 / oEll ^ 3) * (6 / 5 : ℝ) := mul_le_mul_of_nonneg_left hrat hcoeff_nn
      _ = (3 / 2 : ℝ) ^ 3 * (6 / 5 : ℝ) / oEll ^ 3 := by ring
  have hnum : 6 * ((3 / 2 : ℝ) ^ 3 * (6 / 5 : ℝ) / oEll ^ 3) / ((1 - oZp) ^ 2) ^ 2 ≤ 15 * 10 ^ 18 := by
    unfold oEll oZp; norm_num
  calc oCL u ≤ 6 * oPackConst / ((1 - oZp) ^ 2) ^ 2 := hCL_le
    _ ≤ 6 * ((3 / 2 : ℝ) ^ 3 * (6 / 5 : ℝ) / oEll ^ 3) / ((1 - oZp) ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPack_le (by norm_num)) (by positivity)
    _ ≤ 15 * 10 ^ 18 := hnum

/-- Proposition S15 (`T2OGainStatement`): assembles the uniform raw gain `3·10⁻²³ I` from the
per-charge inequality (Lemma S14) and the global test (Lemma S9). -/
theorem gain_of (hG : T2OPerChargeStatement) (hA : T2OGlobalTestStatement) : T2OGainStatement := by
  intro N h P cap decay hN hh hState
  have ht : TrialDensity h cap decay := trialDensity_of_rawState hN hh hState
  obtain ⟨hr1_eq, _, _, _, _, _, _, _, _, _, _, hr1_nn, hderiv_int, _, hr2_nn, _⟩ := T2.A.reserves ht
  obtain ⟨_, _, hMeanOvNN, _⟩ := T2.B.overlap_of T2.A.trial hN hh hState
  have hI_nn : 0 ≤ raw.power h := integral_nonneg fun y => Real.rpow_nonneg (hh.pos y).le _
  have hoR1_nn : 0 ≤ oReserveOne h := by
    have hdef_nn : 0 ≤ oEulerDeficit h := by
      have hl1 : (0 : ℝ) < t2LambdaOne := by unfold t2LambdaOne; norm_num
      have h1 : 0 ≤ t2LambdaOne * oEulerDeficit h := hr1_eq ▸ hr1_nn
      exact nonneg_of_mul_nonneg_right h1 hl1
    unfold oReserveOne oLambdaOne t2LambdaOne
    linarith
  have hderiv_nonneg : 0 ≤ ∫ p, derivativeReserveKernel h p ∂(Measure.prod du ν) := by
    have hl2 : (0 : ℝ) < t2LambdaTwo / 6 := by unfold t2LambdaTwo; norm_num
    have h1 : 0 ≤ (t2LambdaTwo / 6) * ∫ p, derivativeReserveKernel h p ∂(Measure.prod du ν) := hr2_nn
    exact nonneg_of_mul_nonneg_right h1 hl2
  have hoR2_nn : 0 ≤ oReserveTwo h := by
    unfold oReserveTwo oLambdaTwo t2LambdaTwo
    linarith
  by_cases hJ : oEulerDeficit h < oTau * raw.power h
  · -- Case 2: small Euler deficit; combine Lemmas S9 and S14 integrated against W over oWindow.
    have hE_int_du : Integrable (fun u => ∫ y, derivativeReserveKernel h (u, y) ∂ν) du :=
      hderiv_int.integral_prod_left
    have hE_int_win : IntegrableOn (fun u => ∫ y, derivativeReserveKernel h (u, y) ∂ν) oWindow volume :=
      IntegrableOn.mono_set hE_int_du oWindow_subset_Ioo_one
    have hE_win_le : (∫ u in oWindow, ∫ y, derivativeReserveKernel h (u, y) ∂ν) ≤
        (120000 / 99 : ℝ) * oReserveTwo h := by
      have h1 : (∫ u in oWindow, ∫ y, derivativeReserveKernel h (u, y) ∂ν) ≤
          ∫ u, (∫ y, derivativeReserveKernel h (u, y) ∂ν) ∂du := by
        rw [← Measure.restrict_restrict_of_subset oWindow_subset_Ioo_one]
        refine setIntegral_le_integral hE_int_du ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        refine integral_nonneg fun y => ?_
        unfold derivativeReserveKernel
        exact mul_nonneg (C0.Z.W_bounds (Ioo_subset_Icc_self hu)).1 (sq_nonneg _)
      have h2 : (∫ u, (∫ y, derivativeReserveKernel h (u, y) ∂ν) ∂du) =
          ∫ p, derivativeReserveKernel h p ∂(Measure.prod du ν) :=
        (integral_prod _ hderiv_int).symm
      have h3 : (∫ p, derivativeReserveKernel h p ∂(Measure.prod du ν)) =
          (120000 / 99 : ℝ) * oReserveTwo h := by
        unfold oReserveTwo oLambdaTwo t2LambdaTwo
        ring
      linarith
    have hW_int_win : IntegrableOn W oWindow volume := by
      unfold oWindow
      exact C0.Z.W_continuous.continuousOn.integrableOn_Icc
    have hWf_int_win : IntegrableOn (fun u => W u * (1 - 25 / (27 * u))) oWindow volume := by
      have hcont : ContinuousOn (fun u => W u * (1 - 25 / (27 * u))) oWindow :=
        C0.Z.W_continuous.continuousOn.mul
          (continuousOn_const.sub
            (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
              (fun u hu => mul_ne_zero (by norm_num : (27 : ℝ) ≠ 0) (oWindow_subset_Ioo_one hu).1.ne')))
      unfold oWindow at hcont ⊢
      exact hcont.integrableOn_Icc
    have hpt : ∀ u ∈ oWindow,
        (99 / 100 : ℝ) * raw.power h * (W u * (1 - 25 / (27 * u))) ≤
          oVarConst * (∫ y, derivativeReserveKernel h (u, y) ∂ν) +
            ((15 * 10 ^ 18 : ℝ) * meanOverlap h P) * W u := by
      intro u hu
      have hu01 := oWindow_subset_Ioo_one hu
      have hW_nn : 0 ≤ W u := (C0.Z.W_bounds (Ioo_subset_Icc_self hu01)).1
      have hfac_nn : 0 ≤ 1 - 25 / (27 * u) := by
        have h1 : (25 / 27 : ℝ) ≤ u := by
          have hzm := hu.1
          unfold oZm at hzm
          norm_num at hzm ⊢
          linarith
        have h2 : 25 / (27 * u) ≤ 1 := by
          rw [div_le_one (by linarith [hu01.1])]
          linarith
        linarith
      have hAu := hA ht hJ u hu
      have hGu := hG hN hh hState u hu
      have hCLu := oCL_le_on_oWindow hu
      have hkern : W u * (∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν) =
          ∫ y, derivativeReserveKernel h (u, y) ∂ν :=
        (integral_const_mul (W u) (fun y => ‖∇ (raw.q h u) y‖ ^ 2)).symm
      have hstep1 : (99 / 100 : ℝ) * raw.power h * (W u * (1 - 25 / (27 * u))) ≤
          W u * ((1 - 25 / (27 * u)) * ∫ y, raw.q h u y ^ 4 ∂ν) := by
        have hle := mul_le_mul_of_nonneg_left hAu (mul_nonneg hW_nn hfac_nn)
        linarith
      have hstep2 : W u * ((1 - 25 / (27 * u)) * ∫ y, raw.q h u y ^ 4 ∂ν) ≤
          oVarConst * (W u * ∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν) +
            (oCL u * meanOverlap h P) * W u := by
        have hle := mul_le_mul_of_nonneg_left hGu hW_nn
        linarith
      have hstep3 : (oCL u * meanOverlap h P) * W u ≤
          ((15 * 10 ^ 18 : ℝ) * meanOverlap h P) * W u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLu hMeanOvNN) hW_nn
      rw [hkern] at hstep2
      linarith
    have hint_le :
        (∫ u in oWindow, (99 / 100 : ℝ) * raw.power h * (W u * (1 - 25 / (27 * u)))) ≤
          ∫ u in oWindow, (oVarConst * (∫ y, derivativeReserveKernel h (u, y) ∂ν) +
            ((15 * 10 ^ 18 : ℝ) * meanOverlap h P) * W u) :=
      setIntegral_mono_on (hWf_int_win.const_mul _)
        ((hE_int_win.const_mul _).add (hW_int_win.const_mul _))
        (by unfold oWindow; exact measurableSet_Icc) hpt
    rw [integral_const_mul,
      integral_add (hE_int_win.const_mul _) (hW_int_win.const_mul _),
      integral_const_mul, integral_const_mul] at hint_le
    have hlhs_ge : (99 / 100 : ℝ) * (125 / 10 ^ 10 : ℝ) * raw.power h ≤
        (99 / 100 : ℝ) * raw.power h * ∫ u in oWindow, W u * (1 - 25 / (27 * u)) := by
      have h1 := mul_le_mul_of_nonneg_left integral_W_factor_oWindow_ge
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 100) hI_nn)
      linarith
    have hrhs1 : oVarConst * (∫ u in oWindow, ∫ y, derivativeReserveKernel h (u, y) ∂ν) ≤
        (4 * 10 ^ 14 : ℝ) * oReserveTwo h := by
      have hvar_pos : 0 ≤ oVarConst := by unfold oVarConst; norm_num
      have h1 := mul_le_mul_of_nonneg_left hE_win_le hvar_pos
      have hcoef : oVarConst * (120000 / 99 : ℝ) ≤ 4 * 10 ^ 14 := by unfold oVarConst; norm_num
      calc oVarConst * (∫ u in oWindow, ∫ y, derivativeReserveKernel h (u, y) ∂ν)
          ≤ oVarConst * ((120000 / 99 : ℝ) * oReserveTwo h) := h1
        _ = (oVarConst * (120000 / 99 : ℝ)) * oReserveTwo h := by ring
        _ ≤ (4 * 10 ^ 14 : ℝ) * oReserveTwo h := mul_le_mul_of_nonneg_right hcoef hoR2_nn
    have hrhs2 : ((15 * 10 ^ 18 : ℝ) * meanOverlap h P) * (∫ u in oWindow, W u) ≤
        (4 * 10 ^ 14 : ℝ) * meanOverlap h P := by
      have h1 := mul_le_mul_of_nonneg_left integral_W_oWindow_lt.le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15 * 10 ^ 18) hMeanOvNN)
      have hcoef : (15 * 10 ^ 18 : ℝ) * (1 / 10 ^ 6 : ℝ) ≤ 4 * 10 ^ 14 := by norm_num
      calc ((15 * 10 ^ 18 : ℝ) * meanOverlap h P) * (∫ u in oWindow, W u)
          ≤ ((15 * 10 ^ 18 : ℝ) * meanOverlap h P) * (1 / 10 ^ 6 : ℝ) := h1
        _ = ((15 * 10 ^ 18 : ℝ) * (1 / 10 ^ 6 : ℝ)) * meanOverlap h P := by ring
        _ ≤ (4 * 10 ^ 14 : ℝ) * meanOverlap h P := mul_le_mul_of_nonneg_right hcoef hMeanOvNN
    have hfinal : (99 / 100 : ℝ) * (125 / 10 ^ 10 : ℝ) * raw.power h ≤
        (4 * 10 ^ 14 : ℝ) * (oReserveTwo h + meanOverlap h P) := by
      linarith [hlhs_ge, hint_le, hrhs1, hrhs2]
    have hdelta_le : oRawDelta * (4 * 10 ^ 14 : ℝ) ≤ (99 / 100 : ℝ) * (125 / 10 ^ 10 : ℝ) := by
      unfold oRawDelta; norm_num
    have hmul_le : (4 * 10 ^ 14 : ℝ) * (oRawDelta * raw.power h) ≤
        (4 * 10 ^ 14 : ℝ) * (oReserveTwo h + meanOverlap h P) := by
      calc (4 * 10 ^ 14 : ℝ) * (oRawDelta * raw.power h)
          = (oRawDelta * (4 * 10 ^ 14 : ℝ)) * raw.power h := by ring
        _ ≤ ((99 / 100 : ℝ) * (125 / 10 ^ 10 : ℝ)) * raw.power h :=
            mul_le_mul_of_nonneg_right hdelta_le hI_nn
        _ = (99 / 100 : ℝ) * (125 / 10 ^ 10 : ℝ) * raw.power h := by ring
        _ ≤ (4 * 10 ^ 14 : ℝ) * (oReserveTwo h + meanOverlap h P) := hfinal
    have hsum_le : oRawDelta * raw.power h ≤ oReserveTwo h + meanOverlap h P :=
      le_of_mul_le_mul_left hmul_le (by norm_num)
    linarith [hsum_le, hoR1_nn]
  · -- Case 1: large Euler deficit; `oReserveOne h` alone supplies `5·10⁻¹⁷ I ≥ 3·10⁻²³ I`.
    have hJ' : oTau * raw.power h ≤ oEulerDeficit h := le_of_not_gt hJ
    have hR1_ge : oLambdaOne * oTau * raw.power h ≤ oReserveOne h := by
      unfold oReserveOne
      have hl1 : 0 ≤ oLambdaOne := by unfold oLambdaOne t2LambdaOne; norm_num
      calc oLambdaOne * oTau * raw.power h
          = oLambdaOne * (oTau * raw.power h) := by ring
        _ ≤ oLambdaOne * oEulerDeficit h := mul_le_mul_of_nonneg_left hJ' hl1
    have hcmp : oRawDelta ≤ oLambdaOne * oTau := by
      unfold oRawDelta oLambdaOne t2LambdaOne oTau; norm_num
    have hraw_le : oRawDelta * raw.power h ≤ oLambdaOne * oTau * raw.power h :=
      mul_le_mul_of_nonneg_right hcmp hI_nn
    linarith [hraw_le, hR1_ge, hoR2_nn, hMeanOvNN]

end

end LiebOxford.Blueprint.T2O.LO

#print axioms LiebOxford.Blueprint.T2O.LO.gain_of
