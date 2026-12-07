import LO_C0_Z_Setup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Z

noncomputable section

theorem cube_rpow_third {z : ℝ} (hz : 0 ≤ z) : (z ^ 3) ^ (1/3 : ℝ) = z := by
  rw [← Real.rpow_natCast_mul hz]
  norm_num

theorem cube_rpow_two_thirds {z : ℝ} (hz : 0 ≤ z) :
    (z ^ 3) ^ (2/3 : ℝ) = z ^ 2 := by
  rw [← Real.rpow_natCast_mul hz, show ((3 : ℕ) : ℝ)*(2/3) = ((2 : ℕ) : ℝ) by norm_num]
  exact Real.rpow_natCast z 2

private theorem cube_rpow_four_thirds {z : ℝ} (hz : 0 ≤ z) :
    (z ^ 3) ^ (4/3 : ℝ) = z ^ 4 := by
  rw [← Real.rpow_natCast_mul hz, show ((3 : ℕ) : ℝ)*(4/3) = ((4 : ℕ) : ℝ) by norm_num]
  exact Real.rpow_natCast z 4

private theorem join_cuberoot : (1/64 : ℝ) ^ (1/3 : ℝ) = 1/4 := by
  simpa only [show (1/4 : ℝ)^3 = 1/64 by norm_num]
    using cube_rpow_third (z := 1/4) (by norm_num)

private theorem T_at_join : T (1 / 64) = 1 / 768 := by
  unfold T
  norm_num

private theorem T_eq_right {u : ℝ} (hu : 1/64 ≤ u) : T u = 1/3072 + u ^ (4/3 : ℝ) / 4 := by
  rcases eq_or_lt_of_le hu with rfl | h
  · rw [T_at_join, show (1/64 : ℝ) = (1/4 : ℝ)^3 by norm_num,
      cube_rpow_four_thirds (by norm_num : (0 : ℝ) ≤ 1/4)]
    norm_num
  · exact ite_eq_right h.not_ge

private def coordinateSlope (u : ℝ) : ℝ :=
  if u ≤ 1/64 then 1/12 else u ^ (1/3 : ℝ) / 3

private theorem T_hasDerivAt (u : ℝ) : HasDerivAt T (coordinateSlope u) u := by
  have hleft (u : ℝ) : HasDerivAt (fun x : ℝ => x/12) (1/12) u :=
    (hasDerivAt_id u).div_const (12 : ℝ)
  have hright {u : ℝ} (hu : 0 < u) :
      HasDerivAt (fun x : ℝ => 1/3072 + x ^ (4/3 : ℝ) / 4) (u ^ (1/3 : ℝ) / 3) u := by
    convert ((Real.hasDerivAt_rpow_const (Or.inl hu.ne') (p := (4/3 : ℝ))).div_const 4).const_add
      (1/3072 : ℝ) using 1
    rw [show (4/3 : ℝ)-1 = 1/3 by norm_num]
    ring
  rcases lt_trichotomy u (1/64) with h | rfl | h
  · rw [coordinateSlope, ite_eq_left h.le]
    apply (hleft _).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with x hx
    exact ite_eq_left (show x ≤ 1/64 from hx.le)
  · have hL : HasDerivWithinAt T (1/12) (Iic (1/64)) (1/64) :=
      (hleft _).hasDerivWithinAt.congr (fun _ hx => ite_eq_left hx) (ite_eq_left le_rfl)
    have hR : HasDerivWithinAt T (1/12) (Ici (1/64)) (1/64) := by
      have hd := hright (u := 1/64) (by norm_num)
      rw [join_cuberoot, show (1/4 : ℝ)/3 = 1/12 by norm_num] at hd
      exact hd.hasDerivWithinAt.congr (fun _ hx => T_eq_right hx) (T_eq_right le_rfl)
    rw [coordinateSlope, ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1/64 : ℝ))]
    exact hL.union hR
  · rw [coordinateSlope, ite_eq_right h.not_ge]
    apply (hright ((by norm_num : (0 : ℝ) < 1/64).trans h)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact T_eq_right (show 1/64 ≤ x from hx.le)

private theorem T_deriv_eq : deriv T = coordinateSlope :=
  funext fun u => (T_hasDerivAt u).deriv

private theorem T_contDiff : ContDiff ℝ 1 T := by
  rw [contDiff_one_iff_deriv, T_deriv_eq]
  refine ⟨fun u => (T_hasDerivAt u).differentiableAt, ?_⟩
  apply continuous_if_le continuous_id continuous_const continuousOn_const
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1/3)).div_const 3).continuousOn
  intro u hu
  change u = 1/64 at hu
  rw [hu, join_cuberoot]
  norm_num

private theorem T_deriv_lower (u : ℝ) : 1/12 ≤ deriv T u := by
  rw [T_deriv_eq, coordinateSlope]
  split_ifs with hu
  · exact le_rfl
  · have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1/64) (le_of_not_ge hu)
        (by norm_num : (0 : ℝ) ≤ 1/3)
    rw [join_cuberoot] at h
    linarith

private theorem T_mono : Monotone T :=
  monotone_of_deriv_nonneg (fun u => (T_hasDerivAt u).differentiableAt) fun u =>
    (by norm_num : (0 : ℝ) ≤ 1/12).trans (T_deriv_lower u)

private theorem T_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ T u := by
  have h := T_mono hu
  have h0 : T 0 = 0 := by norm_num [T]
  rwa [h0] at h

theorem integral_cube {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (a^3) (b^3))) :
    (∫ t in a^3..b^3, g t) = ∫ z in a..b, g (z^3) * (3*z^2) := by
  symm
  apply intervalIntegral.integral_comp_mul_deriv'
    (f := fun z : ℝ => z^3) (f' := fun z => 3*z^2)
  · intro z _
    exact (hasDerivAt_pow 3 z).congr_deriv (by simp)
  · exact (by fun_prop : Continuous (fun z : ℝ => 3*z^2)).continuousOn
  · rw [uIcc_of_le hab]
    refine hg.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨pow_le_pow_left₀ ha hz.1 3, pow_le_pow_left₀ (ha.trans hz.1) hz.2 3⟩

private theorem moment_integrable : Integrable (fun u => bulkLaw u * T u) volume := by
  refine (S.bulkLaw_integrable.const_mul (T 1)).mono'
    (S.bulkLaw_measurable.mul T_contDiff.continuous.measurable).aestronglyMeasurable ?_
  apply ae_of_all
  intro u
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [Real.norm_of_nonneg (mul_nonneg (S.bulkLaw_nonneg u) (T_nonneg hu.1.le)), mul_comm (T 1)]
    exact mul_le_mul_of_nonneg_left (T_mono hu.2.le) (S.bulkLaw_nonneg u)
  · simp [show bulkLaw u = 0 from ite_eq_right hu]

private theorem bulkLaw_cube_mul {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    bulkLaw (z^3) * (3*z^2) = (3/2) * (1-z^2) := by
  rcases eq_or_lt_of_le hz.2 with rfl | hz1
  · norm_num [bulkLaw]
  have h3 : z^3 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos hz.1 _, by
    simpa only [one_pow] using pow_lt_pow_left₀ hz1 hz.1.le (by norm_num : 3 ≠ 0)⟩
  rw [bulkLaw, ite_eq_left (show 0 < z^3 ∧ z^3 < 1 from h3), Real.rpow_neg (pow_nonneg hz.1.le 3), cube_rpow_two_thirds hz.1.le]
  field_simp [hz.1.ne']

/-- The first moment of the charge law, before centering. -/
private def moment (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, bulkLaw u * T u

def momentLeft (z : ℝ) : ℝ := z^4/32 - z^6/48
def momentRight (z : ℝ) : ℝ := z/2048 - z^3/6144 + 3*z^5/40 - 3*z^7/56

private theorem moment_left {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1/4)) :
    moment (z^3) = momentLeft z := by
  have hz3 : z^3 ≤ (1/64 : ℝ) := by
    simpa only [show (1/4 : ℝ)^3 = 1/64 by norm_num] using
      pow_le_pow_left₀ hz.1 hz.2 3
  have hm : ContinuousOn (fun u => bulkLaw u * T u) (Icc 0 (z^3)) := by
    refine (by fun_prop (disch := norm_num) : Continuous fun u : ℝ => (u^(1/3 : ℝ) - u) / 24).continuousOn.congr ?_
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · norm_num [bulkLaw, T]
    have hu64 := hu.2.trans hz3
    have hu1 := hu64.trans_lt (by norm_num : (1/64 : ℝ) < 1)
    change bulkLaw u * T u = (u^(1/3 : ℝ)-u)/24
    have he : u ^ (-(2/3 : ℝ)) * u = u ^ (1/3 : ℝ) := by
      rw [← Real.rpow_add_one hu0.ne', show -(2/3 : ℝ)+1 = 1/3 by norm_num]
    rw [T, ite_eq_left hu64, bulkLaw, ite_eq_left ⟨hu0, hu1⟩]
    linear_combination he / 24
  have hchange := integral_cube (a := 0) (b := z) le_rfl hz.1 (by simpa using hm)
  rw [moment, ← zero_pow (by norm_num : 3 ≠ 0), hchange]
  have hpoly : (∫ t in (0:ℝ)..z, bulkLaw (t^3) * T (t^3) * (3*t^2)) =
      ∫ t in (0:ℝ)..z, (3/2 : ℝ) * (1-t^2) * (t^3/12) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hz.1]
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · norm_num
    have ht4 := ht.2.trans hz.2
    have ht3 : t^3 ≤ (1/64 : ℝ) := by
      simpa only [show (1/4 : ℝ)^3 = 1/64 by norm_num] using pow_le_pow_left₀ ht.1 ht4 3
    dsimp only
    rw [T, ite_eq_left ht3, mul_right_comm, bulkLaw_cube_mul ⟨ht0, ht4.trans (by norm_num)⟩]
  rw [hpoly]
  have hd (t : ℝ) : HasDerivAt momentLeft ((3/2 : ℝ) * (1-t^2) * (t^3/12)) t := by
    unfold momentLeft
    convert (((hasDerivAt_pow 4 t).div_const 32).sub ((hasDerivAt_pow 6 t).div_const 48)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t : ℝ => (3/2 : ℝ) * (1-t^2) * (t^3/12))).intervalIntegrable _ _)]
  simp [momentLeft]

private theorem moment_right {z : ℝ} (hz : z ∈ Icc (1/4 : ℝ) 1) :
    moment (z^3) = momentLeft (1/4) + (momentRight z - momentRight (1/4)) := by
  let j : ℝ := 1/4
  have hj : j^3 = (1/64 : ℝ) := by norm_num [j]
  have hjle : j ≤ z := hz.1
  have h₀ : 0 ≤ j := by norm_num [j]
  have hm : ContinuousOn (fun u => bulkLaw u * T u) (Icc (j^3) (z^3)) :=
    (bulkLaw_continuousOn.mono fun _ (hu : _ ∈ Icc (j^3) (z^3)) => (by norm_num [j] : (0:ℝ) < j^3).trans_le hu.1).mul
      T_contDiff.continuous.continuousOn
  have hd (t : ℝ) :
      HasDerivAt momentRight ((3/2 : ℝ) * (1-t^2) * (1/3072 + t^4/4)) t := by
    have h := ((((hasDerivAt_id t).div_const 2048).sub ((hasDerivAt_pow 3 t).div_const 6144)).add
      (((hasDerivAt_pow 5 t).const_mul 3).div_const 40)).sub
      (((hasDerivAt_pow 7 t).const_mul 3).div_const 56)
    exact (h.congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_deriv (by ring)
  have hs : (∫ u in j^3..z^3, bulkLaw u * T u) =
      ∫ t in j..z, (3/2 : ℝ) * (1-t^2) * (1/3072+t^4/4) := by
    rw [integral_cube h₀ hjle hm]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hjle]
    intro t ht
    have ht3 : (1/64 : ℝ) ≤ t^3 := hj ▸ pow_le_pow_left₀ h₀ ht.1 3
    dsimp only
    rw [T_eq_right ht3, cube_rpow_four_thirds (h₀.trans ht.1), mul_right_comm,
      bulkLaw_cube_mul ⟨(by norm_num [j] : 0 < j).trans_le ht.1, ht.2.trans hz.2⟩]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t : ℝ => (3/2 : ℝ) * (1-t^2) * (1/3072+t^4/4))).intervalIntegrable _ _)]
    at hs
  have hL := moment_left (z := j) (by norm_num [j])
  unfold moment at hL ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := j^3)
    moment_integrable.intervalIntegrable moment_integrable.intervalIntegrable, hL, hs]

theorem charge_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℝ → E) :
    (∫ u, g u ∂chargeMeasure) = ∫ u in Ioo (0:ℝ) 1, bulkLaw u • g u := by
  rw [chargeMeasure, integral_withDensity_eq_integral_toReal_smul
    S.bulkLaw_measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (S.bulkLaw_nonneg u)]
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hu]
  · rw [indicator_of_notMem hu, show bulkLaw u = 0 from ite_eq_right hu, zero_smul]

private theorem coordMean_eq_moment : coordMean T = moment 1 := by
  rw [coordMean, charge_integral, moment, integral_Ioo_as_interval zero_le_one]
  rfl

theorem coordMean_eq : coordMean T = 149197/6881280 := by
  rw [coordMean_eq_moment, ← one_pow 3, moment_right (z := 1) (by norm_num)]
  norm_num [momentLeft, momentRight]

private theorem T_integrates : Integrates chargeMeasure T (149197/6881280) := by
  refine ⟨?_, coordMean_eq⟩
  rw [chargeMeasure, integrable_withDensity_iff_integrable_smul'
    S.bulkLaw_measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (S.bulkLaw_nonneg _), smul_eq_mul] using moment_integrable


private def centeredLaw (u : ℝ) : ℝ := (coordMean T - T u) * bulkLaw u

private theorem centered_integrable : Integrable centeredLaw volume := by
  have he : centeredLaw = fun u => coordMean T * bulkLaw u - bulkLaw u * T u := by
    funext u
    unfold centeredLaw
    ring
  rw [he]
  exact (S.bulkLaw_integrable.const_mul _).sub moment_integrable

private theorem centered_primitive (t : ℝ) :
    primF centeredLaw t = coordMean T * primF bulkLaw t - moment t := by
  have hcongr : (∫ u in (0:ℝ)..t, centeredLaw u) =
      ∫ u in (0:ℝ)..t, coordMean T * bulkLaw u - bulkLaw u * T u := by
    apply intervalIntegral.integral_congr
    intro u _
    unfold centeredLaw
    ring
  rw [primF, hcongr, intervalIntegral.integral_sub
    (S.bulkLaw_integrable.const_mul _).intervalIntegrable moment_integrable.intervalIntegrable,
    intervalIntegral.integral_const_mul]
  rfl

private theorem centered_at_one : primF centeredLaw 1 = 0 := by
  rw [centered_primitive, C.primF_bulk_of_ge_one le_rfl, coordMean_eq_moment, mul_one, sub_self]

private theorem K_at_zero : K T 0 = 0 := by simp [K]
private theorem K_at_one : K T 1 = 0 := by simp [K]

private theorem K_closed {t : ℝ} (ht : t ∈ Icc 0 1) :
    K T t = primF centeredLaw t / deriv T t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [K_at_zero, primF, intervalIntegral.integral_same, zero_div]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [K_at_one, centered_at_one, zero_div]
  rw [K, ite_eq_left ⟨ht0, ht1⟩, integral_Ioo_as_interval ht0.le]
  rfl

private theorem K_continuousOn : ContinuousOn (K T) (Icc 0 1) := by
  refine (((intervalIntegral.continuous_primitive
    (fun _ _ => centered_integrable.intervalIntegrable) 0).continuousOn).div
    ((contDiff_one_iff_deriv.mp T_contDiff).2.continuousOn)
    (fun t _ => ne_of_gt ((by norm_num : (0:ℝ) < 1/12).trans_le (T_deriv_lower t)))).congr
    (fun _ ht => K_closed ht)

private theorem K_bounds {t : ℝ} (ht : t ∈ Icc 0 1) :
    K T t ∈ Icc 0 (12 * coordMean T * primF bulkLaw t) ∧
      12 * coordMean T * primF bulkLaw t ≤ 18 * coordMean T * t ^ (1/3 : ℝ) := by
  have hmean : 0 ≤ coordMean T := by rw [coordMean_eq]; norm_num
  have hden : 0 < deriv T t := (by norm_num : (0:ℝ) < 1/12).trans_le (T_deriv_lower t)
  have hF := C.primF_bulk_bounds ht.1
  have hlo : 0 ≤ primF centeredLaw t := by
    by_cases htμ : T t ≤ coordMean T
    · rw [primF, ← integral_Ioo_as_interval ht.1]
      exact setIntegral_nonneg measurableSet_Ioo fun s hs =>
        mul_nonneg (sub_nonneg.mpr ((T_mono hs.2.le).trans htμ)) (S.bulkLaw_nonneg s)
    · have htail : (∫ s in t..1, centeredLaw s) ≤ 0 := by
        rw [← integral_Ioo_as_interval ht.2]
        exact setIntegral_nonpos measurableSet_Ioo fun s hs =>
          mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr ((le_of_not_ge htμ).trans (T_mono hs.1.le))) (S.bulkLaw_nonneg s)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := t) (c := 1)
        centered_integrable.intervalIntegrable centered_integrable.intervalIntegrable
      change primF centeredLaw t + (∫ s in t..1, centeredLaw s) = primF centeredLaw 1 at hsplit
      rw [centered_at_one] at hsplit
      linarith
  have hmoment : 0 ≤ moment t := by
    rw [moment, ← integral_Ioo_as_interval ht.1]
    exact setIntegral_nonneg measurableSet_Ioo fun s hs =>
      mul_nonneg (S.bulkLaw_nonneg s) (T_nonneg hs.1.le)
  have hupper : primF centeredLaw t ≤ coordMean T * primF bulkLaw t := by
    rw [centered_primitive]
    exact sub_le_self _ hmoment
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [K_closed ht]
    exact div_nonneg hlo hden.le
  · rw [K_closed ht]
    calc
      _ ≤ primF centeredLaw t / (1/12) := div_le_div_of_nonneg_left hlo (by norm_num) (T_deriv_lower t)
      _ ≤ (coordMean T * primF bulkLaw t) / (1/12) := div_le_div_of_nonneg_right hupper (by norm_num)
      _ = _ := by ring
  · rw [C.primF_bulk_of_Icc ht]
    nlinarith [mul_nonneg hmean ht.1]

def centeredLeft (z : ℝ) : ℝ :=
  coordMean T * (3*z-z^3)/2 - momentLeft z

def centeredRight (z : ℝ) : ℝ :=
  coordMean T * (3*z-z^3)/2 - (momentLeft (1/4) + (momentRight z - momentRight (1/4)))

theorem K_cube_left {z : ℝ} (hz : z ∈ Icc (0:ℝ) (1/4)) :
    K T (z^3) = 12 * centeredLeft z := by
  have hz3 : z^3 ≤ (1/64 : ℝ) := by
    simpa only [show (1/4 : ℝ)^3 = 1/64 by norm_num] using pow_le_pow_left₀ hz.1 hz.2 3
  have hI : z^3 ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg hz.1 _, hz3.trans (by norm_num)⟩
  rw [K_closed hI, T_deriv_eq, coordinateSlope, ite_eq_left hz3, centered_primitive,
    C.primF_bulk_of_Icc hI, cube_rpow_third hz.1, moment_left hz, centeredLeft]
  ring

theorem K_cube_right {z : ℝ} (hz : z ∈ Icc (1/4:ℝ) 1) :
    K T (z^3) = centeredRight z / (z/3) := by
  have hz0 : 0 ≤ z := (by norm_num : (0:ℝ) ≤ 1/4).trans hz.1
  have hI : z^3 ∈ Icc (0:ℝ) 1 :=
    ⟨pow_nonneg hz0 _, by simpa only [one_pow] using pow_le_pow_left₀ hz0 hz.2 3⟩
  have hd : deriv T (z^3) = z/3 := by
    rw [T_deriv_eq, coordinateSlope]
    rcases eq_or_lt_of_le hz.1 with rfl | h
    · norm_num
    · have h3 : (1/64 : ℝ) < z^3 := by
        simpa only [show (1/4 : ℝ)^3 = 1/64 by norm_num] using
          pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : 3 ≠ 0)
      rw [ite_eq_right h3.not_ge, cube_rpow_third hz0]
  rw [K_closed hI, hd, centered_primitive, C.primF_bulk_of_Icc hI,
    cube_rpow_third hz0, moment_right hz, centeredRight]
  congr 1
  ring

theorem coordinateCert : CoordinateStatement :=
  ⟨T_contDiff.contDiffOn, fun t _ => T_deriv_lower t, T_at_join,
    by simp [T_deriv_eq, coordinateSlope], T_integrates,
    K_continuousOn, K_at_zero, K_at_one, fun _ => K_bounds⟩

end

end LiebOxford.Blueprint.C0.Z
