import LO_T2_Statement
import LO_C0_Z_Coordinate

/-!
# Strengthened Prefix Positivity Certificate (`T2L2CertificateStatement`)

Proves `strengthenedPrefix a > 0` for every `a ∈ (0, 1]` at `α = 199 / 200` directly via
elementary algebraic concavity of the reduced Laurent factor `signFactorRStar` on `[1/4, 1]`
(matching Proposition S8 of the Supplemental Material, with zero Bernstein polynomials).
-/

open MeasureTheory Set
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0

namespace LiebOxford.Blueprint.T2.A

noncomputable section

private theorem strengthenedDensity_continuousOn :
    ContinuousOn (fun t : ℝ => (t2Alpha * W t - K T t) * t ^ (2 / 3 : ℝ)) (Icc 0 1) :=
  ((continuousOn_const.mul Z.W_continuous.continuousOn).sub Z.coordinateCert.2.2.2.2.2.1).mul
    (Real.continuous_rpow_const (by norm_num)).continuousOn

private def dLeftStar (z : ℝ) : ℝ :=
  3 * t2Alpha * ((6 / 5) * z ^ 5 - (9 / 4) * z ^ 6 + (3 / 2) * z ^ 8 - (9 / 20) * z ^ 10) -
    36 * z ^ 4 * Z.centeredLeft z

private def dRightStar (z : ℝ) : ℝ :=
  3 * t2Alpha * ((6 / 5) * z ^ 5 - (9 / 4) * z ^ 6 + (3 / 2) * z ^ 8 - (9 / 20) * z ^ 10) -
    9 * z ^ 3 * Z.centeredRight z

/-- Reduced sign factor `R_*(z) = dRightStar(z) / (3 z⁴ (1 - z)²)` on `[1/4, 1]` at `α = 199 / 200`.
Every nonlinear term (`z⁻¹`, `z²`, `z³`, `z⁴`) has a strictly negative coefficient, so `R_*` is
strictly concave on `(0, ∞)`. -/
private def signFactorRStar (z : ℝ) : ℝ :=
  -(499 / 2293760) * z⁻¹ - 442867 / 4587520 + (876 / 875) * z - (3021 / 28000) * z ^ 2 -
    (17037 / 14000) * z ^ 3 - (17037 / 28000) * z ^ 4

private theorem dRightStar_eq_signFactorRStar {z : ℝ} (hz : z ≠ 0) :
    dRightStar z = 3 * z ^ 4 * (1 - z) ^ 2 * signFactorRStar z := by
  unfold dRightStar signFactorRStar Z.centeredRight Z.momentLeft Z.momentRight t2Alpha
  rw [Z.coordMean_eq]
  field_simp [hz]
  ring

/-- Elementary algebraic concavity of `signFactorRStar` on `(0, ∞)`. -/
private theorem signFactorRStar_concave {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * signFactorRStar x + t * signFactorRStar y ≤ signFactorRStar ((1 - t) * x + t * y) := by
  set u := 1 - t
  set m := u * x + t * y
  have hu : 0 ≤ u := by linarith
  have hm : 0 < m := by
    by_cases ht : t = 0
    · simp only [m, u, ht, sub_zero, one_mul, zero_mul, add_zero]; exact hx
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith
  have hinv : m⁻¹ ≤ u * x⁻¹ + t * y⁻¹ := by
    have hdiff : u * x⁻¹ + t * y⁻¹ - m⁻¹ = t * u * (x - y) ^ 2 / (x * y * m) := by
      have : u + t = 1 := by ring
      field_simp [hx.ne', hy.ne', hm.ne']
      ring
    have hnn : 0 ≤ t * u * (x - y) ^ 2 / (x * y * m) := by positivity
    linarith
  have h2 : m ^ 2 ≤ u * x ^ 2 + t * y ^ 2 := by
    have : u * x ^ 2 + t * y ^ 2 - m ^ 2 = t * u * (x - y) ^ 2 := by
      simp only [m, u]; ring
    nlinarith [mul_nonneg (mul_nonneg ht0 hu) (sq_nonneg (x - y))]
  have h3 : m ^ 3 ≤ u * x ^ 3 + t * y ^ 3 := by
    have : u * x ^ 3 + t * y ^ 3 - m ^ 3 = t * u * (x - y) ^ 2 * ((1 + u) * x + (1 + t) * y) := by
      simp only [m, u]; ring
    have hnn : 0 ≤ t * u * (x - y) ^ 2 * ((1 + u) * x + (1 + t) * y) := by positivity
    linarith
  have h4 : m ^ 4 ≤ u * x ^ 4 + t * y ^ 4 := by
    have : u * x ^ 4 + t * y ^ 4 - m ^ 4 =
        t * u * (x - y) ^ 2 * ((x + y) ^ 2 + u * x ^ 2 + t * y ^ 2 + m ^ 2) := by
      simp only [m, u]; ring
    have hnn : 0 ≤ t * u * (x - y) ^ 2 * ((x + y) ^ 2 + u * x ^ 2 + t * y ^ 2 + m ^ 2) := by positivity
    linarith
  unfold signFactorRStar
  change _ ≤ -(499 / 2293760) * m⁻¹ - 442867 / 4587520 + (876 / 875) * m - (3021 / 28000) * m ^ 2 -
    (17037 / 14000) * m ^ 3 - (17037 / 28000) * m ^ 4
  have hlin : (1 - t) * x + t * y = m := rfl
  nlinarith

private theorem strengthenedPrefix_eq_left_integral {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 4)) :
    strengthenedPrefix a = ∫ z in (0 : ℝ)..a, dLeftStar z := by
  let g := fun t : ℝ => (t2Alpha * W t - K T t) * t ^ (2 / 3 : ℝ)
  have ha3 : 0 ≤ a ^ 3 := pow_nonneg ha.1 _
  have ha31 : a ^ 3 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ ha.1 (ha.2.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)) 3
  have hcont : ContinuousOn g (Icc ((0 : ℝ) ^ 3) (a ^ 3)) := by
    simp only [zero_pow (by norm_num : 3 ≠ 0)]
    exact strengthenedDensity_continuousOn.mono fun _ ht => ⟨ht.1, ht.2.trans ha31⟩
  rw [strengthenedPrefix, Z.integral_Ioo_as_interval ha3]
  change (∫ t in (0 : ℝ)..a ^ 3, g t) = _
  conv_lhs => rw [← zero_pow (by norm_num : 3 ≠ 0)]
  rw [Z.integral_cube le_rfl ha.1 hcont]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ha.1]
  intro z hz
  dsimp [g, dLeftStar]
  rw [W, Z.cube_rpow_third hz.1, Z.cube_rpow_two_thirds hz.1,
    Z.K_cube_left ⟨hz.1, hz.2.trans ha.2⟩]
  ring

private theorem strengthenedPrefix_sub_right_integral {a b : ℝ}
    (ha : a ∈ Icc (1 / 4 : ℝ) 1) (hb : b ∈ Icc (1 / 4 : ℝ) 1) (hab : a ≤ b) :
    strengthenedPrefix b - strengthenedPrefix a = ∫ z in a..b, dRightStar z := by
  let g := fun t : ℝ => (t2Alpha * W t - K T t) * t ^ (2 / 3 : ℝ)
  have ha0 : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans ha.1
  have hb0 : 0 ≤ b := ha0.trans hab
  have ha3 : 0 ≤ a ^ 3 := pow_nonneg ha0 _
  have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb0 _
  have hab3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha0 hab 3
  have hb31 : b ^ 3 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hb0 hb.2 3
  have hcontL := strengthenedDensity_continuousOn.mono
    (show Icc 0 (a ^ 3) ⊆ Icc 0 1 from fun _ ht => ⟨ht.1, ht.2.trans (hab3.trans hb31)⟩)
  have hcontR := strengthenedDensity_continuousOn.mono
    (show Icc (a ^ 3) (b ^ 3) ⊆ Icc 0 1 from fun _ ht => ⟨ha3.trans ht.1, ht.2.trans hb31⟩)
  have hsplit : strengthenedPrefix b = strengthenedPrefix a + (∫ t in a ^ 3..b ^ 3, g t) := by
    unfold strengthenedPrefix
    rw [Z.integral_Ioo_as_interval hb3, Z.integral_Ioo_as_interval ha3]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcontL.intervalIntegrable_of_Icc ha3) (hcontR.intervalIntegrable_of_Icc hab3)).symm
  rw [show strengthenedPrefix b - strengthenedPrefix a = ∫ t in a ^ 3..b ^ 3, g t by linarith,
    Z.integral_cube ha0 hab hcontR]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro z hz
  have hz0 : 0 < z := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (ha.1.trans hz.1)
  dsimp [g, dRightStar]
  rw [W, Z.cube_rpow_third hz0.le, Z.cube_rpow_two_thirds hz0.le,
    Z.K_cube_right ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩]
  field_simp [hz0.ne']
  ring

private theorem dLeftStar_pos {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) (1 / 4)) : 0 < dLeftStar z := by
  have hz3 : z ^ 3 ∈ Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hz.1.le _, by
      have h := pow_le_pow_left₀ hz.1.le (hz.2.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)) 3
      simpa using h⟩
  have hK : K T (z ^ 3) ≤ 18 * coordMean T * z := by
    have hKb := Z.coordinateCert.2.2.2.2.2.2.2.2 (z ^ 3) hz3
    have h := hKb.1.2.trans hKb.2
    rwa [Z.cube_rpow_third hz.1.le] at h
  have hW : W (z ^ 3) = (6 / 5) * z - (9 / 4) * z ^ 2 + (3 / 2) * z ^ 4 - (9 / 20) * z ^ 6 := by
    rw [W, Z.cube_rpow_third hz.1.le]
  have hd : dLeftStar z = 3 * z ^ 4 * (t2Alpha * W (z ^ 3) - K T (z ^ 3)) := by
    rw [hW, Z.K_cube_left ⟨hz.1.le, hz.2⟩]
    unfold dLeftStar; ring
  rw [hd]
  have hWlo : (3 / 5 : ℝ) * z ≤ W (z ^ 3) := by
    rw [hW]
    have hz2 : z ^ 2 ≤ (1 / 4 : ℝ) * z := by nlinarith [hz.1, hz.2]
    have hz6 : z ^ 6 ≤ (1 / 4 : ℝ) ^ 5 * z := by
      have : z ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ hz.1.le hz.2 5
      nlinarith [hz.1]
    have hz4 : 0 ≤ z ^ 4 := by positivity
    nlinarith
  have hmean : 18 * coordMean T < t2Alpha * (3 / 5) := by
    rw [Z.coordMean_eq]; norm_num [t2Alpha]
  have hpos : 0 < t2Alpha * W (z ^ 3) - K T (z ^ 3) := by
    have ha : (0 : ℝ) < t2Alpha := by norm_num [t2Alpha]
    nlinarith [hz.1]
  have hz0 : 0 < z := hz.1
  positivity

private theorem strengthenedPrefix_pos_left {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1 / 4)) :
    0 < strengthenedPrefix a := by
  rw [strengthenedPrefix_eq_left_integral ⟨ha.1.le, ha.2⟩]
  have hcont : Continuous dLeftStar := by unfold dLeftStar Z.centeredLeft Z.momentLeft; fun_prop
  exact intervalIntegral.integral_pos ha.1 hcont.continuousOn
    (fun z hz => (dLeftStar_pos ⟨hz.1, hz.2.trans ha.2⟩).le) ⟨a, ⟨ha.1.le, le_rfl⟩, dLeftStar_pos ha⟩

private theorem strengthenedPrefix_at_quarter :
    strengthenedPrefix (1 / 4) = 7048206309 / 165356240896000 := by
  let PL : ℝ → ℝ := fun z =>
    23044593 / 57344000 * z ^ 6 - 5373 / 5600 * z ^ 7 + 447591 / 9175040 * z ^ 8 +
      249 / 400 * z ^ 9 - 8373 / 44000 * z ^ 11
  have hPL (z : ℝ) : HasDerivAt PL (dLeftStar z) z := by
    have hp := (((((hasDerivAt_pow 6 z).const_mul (23044593 / 57344000 : ℝ)).sub
      ((hasDerivAt_pow 7 z).const_mul (5373 / 5600 : ℝ))).add
      ((hasDerivAt_pow 8 z).const_mul (447591 / 9175040 : ℝ))).add
      ((hasDerivAt_pow 9 z).const_mul (249 / 400 : ℝ))).sub
      ((hasDerivAt_pow 11 z).const_mul (8373 / 44000 : ℝ))
    refine (hp.congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_deriv ?_
    unfold dLeftStar Z.centeredLeft Z.momentLeft t2Alpha; rw [Z.coordMean_eq]; ring
  rw [strengthenedPrefix_eq_left_integral (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hPL z)
      ((by unfold dLeftStar Z.centeredLeft Z.momentLeft; fun_prop :
        Continuous dLeftStar).intervalIntegrable _ _)]
  norm_num [PL]

private theorem strengthenedPrefix_at_one :
    strengthenedPrefix 1 = 217133139 / 46299747450880 := by
  let PR : ℝ → ℝ := fun z =>
    -(1497 / 9175040) * z ^ 4 - 1322613 / 22937600 * z ^ 5 + 597 / 1000 * z ^ 6 -
      151850301 / 160563200 * z ^ 7 + 229 / 400 * z ^ 9 - 51111 / 308000 * z ^ 11
  have hPR (z : ℝ) : HasDerivAt PR (dRightStar z) z := by
    have hp := ((((((hasDerivAt_pow 4 z).const_mul (-(1497 / 9175040 : ℝ))).sub
      ((hasDerivAt_pow 5 z).const_mul (1322613 / 22937600 : ℝ))).add
      ((hasDerivAt_pow 6 z).const_mul (597 / 1000 : ℝ))).sub
      ((hasDerivAt_pow 7 z).const_mul (151850301 / 160563200 : ℝ))).add
      ((hasDerivAt_pow 9 z).const_mul (229 / 400 : ℝ))).sub
      ((hasDerivAt_pow 11 z).const_mul (51111 / 308000 : ℝ))
    refine (hp.congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_deriv ?_
    unfold dRightStar Z.centeredRight Z.momentLeft Z.momentRight t2Alpha; rw [Z.coordMean_eq]; ring
  have hR : strengthenedPrefix 1 - strengthenedPrefix (1 / 4) = PR 1 - PR (1 / 4) := by
    rw [strengthenedPrefix_sub_right_integral (by norm_num) (by norm_num) (by norm_num),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hPR z)
        ((by unfold dRightStar Z.centeredRight Z.momentLeft Z.momentRight; fun_prop :
          Continuous dRightStar).intervalIntegrable _ _)]
  have hsum : strengthenedPrefix 1 = strengthenedPrefix (1 / 4) + (PR 1 - PR (1 / 4)) := by linarith
  rw [hsum, strengthenedPrefix_at_quarter]
  norm_num [PR]

private theorem strengthenedPrefix_pos_right {a : ℝ} (ha : a ∈ Icc (1 / 4 : ℝ) 1) :
    0 < strengthenedPrefix a := by
  have hR_quarter : 0 < signFactorRStar (1 / 4) := by unfold signFactorRStar; norm_num
  by_cases hRa : 0 ≤ signFactorRStar a
  · have hge : 0 ≤ strengthenedPrefix a - strengthenedPrefix (1 / 4) := by
      rw [strengthenedPrefix_sub_right_integral (by norm_num) ha ha.1]
      apply intervalIntegral.integral_nonneg ha.1
      intro z hz
      have hz0 : 0 < z := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hz.1
      rw [dRightStar_eq_signFactorRStar hz0.ne']
      have hRz : 0 ≤ signFactorRStar z := by
        rcases eq_or_lt_of_le ha.1 with hqa | hqa
        · have : z = 1 / 4 := by linarith [hz.1, hz.2]
          rw [this]; exact hR_quarter.le
        · set t := (z - 1 / 4) / (a - 1 / 4)
          have ht0 : 0 ≤ t := div_nonneg (by linarith [hz.1]) (by linarith)
          have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hz.2])
          have hz_eq : (1 - t) * (1 / 4 : ℝ) + t * a = z := by
            have hne : a - 1 / 4 ≠ 0 := by linarith
            dsimp only [t]
            calc (1 - (z - 1 / 4) / (a - 1 / 4)) * (1 / 4) + (z - 1 / 4) / (a - 1 / 4) * a
                = 1 / 4 + (z - 1 / 4) / (a - 1 / 4) * (a - 1 / 4) := by ring
              _ = 1 / 4 + (z - 1 / 4) := by rw [div_mul_cancel₀ _ hne]
              _ = z := by ring
          have hc := signFactorRStar_concave (by norm_num : (0 : ℝ) < 1 / 4)
            ((by norm_num : (0 : ℝ) < 1 / 4).trans hqa) ht0 ht1
          rw [hz_eq] at hc
          nlinarith [hR_quarter.le]
      positivity
    linarith [strengthenedPrefix_pos_left (a := 1 / 4) (by norm_num)]
  · push Not at hRa
    have hle : 0 ≤ -(strengthenedPrefix 1 - strengthenedPrefix a) := by
      rw [strengthenedPrefix_sub_right_integral ha (by norm_num) ha.2, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg ha.2
      intro z hz
      have hz0 : 0 < z := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (ha.1.trans hz.1)
      rw [dRightStar_eq_signFactorRStar hz0.ne']
      have hRz : signFactorRStar z ≤ 0 := by
        rcases eq_or_lt_of_le hz.1 with rfl | haz
        · exact hRa.le
        · have hqa : (1 / 4 : ℝ) < a := by
            rcases eq_or_lt_of_le ha.1 with h | h
            · rw [← h] at hRa; linarith
            · exact h
          set t := (a - 1 / 4) / (z - 1 / 4)
          have ht0 : 0 < t := div_pos (by linarith) (by linarith)
          have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          have ha_eq : (1 - t) * (1 / 4 : ℝ) + t * z = a := by
            have hne : z - 1 / 4 ≠ 0 := by linarith
            dsimp only [t]
            calc (1 - (a - 1 / 4) / (z - 1 / 4)) * (1 / 4) + (a - 1 / 4) / (z - 1 / 4) * z
                = 1 / 4 + (a - 1 / 4) / (z - 1 / 4) * (z - 1 / 4) := by ring
              _ = 1 / 4 + (a - 1 / 4) := by rw [div_mul_cancel₀ _ hne]
              _ = a := by ring
          have hc := signFactorRStar_concave (by norm_num : (0 : ℝ) < 1 / 4) hz0 ht0.le ht1
          rw [ha_eq] at hc
          nlinarith [hR_quarter]
      have hprod : 3 * z ^ 4 * (1 - z) ^ 2 * signFactorRStar z ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hRz
      linarith
    linarith [strengthenedPrefix_at_one]

/-- Concavity-based prefix certificate for `α = 199 / 200` (`T2L2CertificateStatement`). -/
theorem l2Certificate : T2L2CertificateStatement := by
  have hsplit : t2Alpha + t2LambdaOne + t2LambdaTwo = 1 := by
    norm_num [t2Alpha, t2LambdaOne, t2LambdaTwo]
  have hint : ∀ a ∈ Icc (0 : ℝ) 1,
      IntegrableOn (fun t => (t2Alpha * W t - K T t) * t ^ (2 / 3 : ℝ)) (Ioo 0 (a ^ 3)) := by
    intro a ha
    refine strengthenedDensity_continuousOn.integrableOn_Icc.mono_set fun t ht => ?_
    have h := pow_le_pow_left₀ ha.1 ha.2 3
    rw [one_pow] at h
    exact ⟨ht.1.le, ht.2.le.trans h⟩
  have hzero : strengthenedPrefix 0 = 0 := by simp [strengthenedPrefix]
  have hpos : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < strengthenedPrefix a := by
    intro a ha
    by_cases ha4 : a ≤ 1 / 4
    · exact strengthenedPrefix_pos_left ⟨ha.1, ha4⟩
    · exact strengthenedPrefix_pos_right ⟨le_of_not_ge ha4, ha.2⟩
  exact ⟨hsplit, hint, hzero, hpos, strengthenedPrefix_at_quarter, strengthenedPrefix_at_one⟩

end

end LiebOxford.Blueprint.T2.A
