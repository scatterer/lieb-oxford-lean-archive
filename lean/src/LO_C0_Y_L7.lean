import LO_C0_Y_Helpers
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# L7: Strong Charge Derivative of `Z` and Scalar Curves `B₁`, `B₂`

Proves `L7Statement` from `L3Statement`, `L4Statement`, `L5Statement`, and `L6Statement`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Gradient BigOperators
open LiebOxford.BlueprintVerify.StoppingRadiusReduction (ballMass ballMass_nonneg ballMass_measurable_prod)
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Y
noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space

/-! ### Helper: `ContDiffOn` on open real intervals from `HasDerivAt` -/

lemma contDiffOn_succ_of_hasDerivAt_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {U : Set ℝ} (hU : IsOpen U) {f f' : ℝ → E}
    (hd : ∀ x ∈ U, HasDerivAt f (f' x) x) (hcd : ContDiffOn ℝ n f' U) :
    ContDiffOn ℝ (n + 1) f U := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
    fun htop => by simp at htop, ?_⟩
  have heq : EqOn (fderiv ℝ f)
      (fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x)) U := by
    intro x hx
    rw [(hd x hx).hasFDerivAt.fderiv]
    ext
    simp
  refine ContDiffOn.congr ?_ heq
  have hclm : ContDiff ℝ n (fun v : E => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)).contDiff
  exact hclm.comp_contDiffOn hcd

private lemma gradient_zero (y : R3) : ∇ (0 : R3 → ℝ) y = 0 := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ (Function.const R3 (0 : ℝ)) y) = 0
  rw [fderiv_const]
  simp

/-! ### Helper: Linearity of `testLaplacian` -/

private lemma testLaplacian_const_mul {q : R3 → ℝ} (hq : ContDiff ℝ 2 q) (a : ℝ) (y : R3) :
    OneSided.S.testLaplacian (fun z => a * q z) y = a * OneSided.S.testLaplacian q y := by
  have hd (v : R3) : Differentiable ℝ (fun z => fderiv ℝ q z v) :=
    ((hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  change (∑ i : Fin 3,
      fderiv ℝ (fun z => fderiv ℝ (fun w => a * q w) z (EuclideanSpace.basisFun (Fin 3) ℝ i))
        y (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
    a * ∑ i : Fin 3,
      fderiv ℝ (fun z => fderiv ℝ q z (EuclideanSpace.basisFun (Fin 3) ℝ i))
        y (EuclideanSpace.basisFun (Fin 3) ℝ i)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [fderiv_const_mul (hq.differentiable (by norm_num) _) a, smul_apply, smul_eq_mul,
    fderiv_const_mul (hd _ y) a]

private lemma testLaplacian_sub {q₁ q₂ : R3 → ℝ} (hq₁ : ContDiff ℝ 2 q₁) (hq₂ : ContDiff ℝ 2 q₂)
    (y : R3) :
    OneSided.S.testLaplacian (fun z => q₁ z - q₂ z) y =
      OneSided.S.testLaplacian q₁ y - OneSided.S.testLaplacian q₂ y := by
  have hd {q : R3 → ℝ} (hq : ContDiff ℝ 2 q) (v : R3) :
      Differentiable ℝ (fun z => fderiv ℝ q z v) :=
    ((hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  change (∑ i : Fin 3,
      fderiv ℝ (fun z => fderiv ℝ (fun w => q₁ w - q₂ w) z (EuclideanSpace.basisFun (Fin 3) ℝ i))
        y (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
    (∑ i : Fin 3,
      fderiv ℝ (fun z => fderiv ℝ q₁ z (EuclideanSpace.basisFun (Fin 3) ℝ i))
        y (EuclideanSpace.basisFun (Fin 3) ℝ i)) -
    (∑ i : Fin 3,
      fderiv ℝ (fun z => fderiv ℝ q₂ z (EuclideanSpace.basisFun (Fin 3) ℝ i))
        y (EuclideanSpace.basisFun (Fin 3) ℝ i))
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [fderiv_fun_sub (hq₁.differentiable (by norm_num) _) (hq₂.differentiable (by norm_num) _),
    sub_apply, fderiv_fun_sub (hd hq₁ _ y) (hd hq₂ _ y)]

/-! ### Helper: Supporting-line convexity and exact radial integral for `Φ_u(v) = v² - (v-u)₊²` -/

private def phiU (u v : ℝ) : ℝ := v ^ 2 - max (v - u) 0 ^ 2

private lemma phiU_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ phiU u v := by
  unfold phiU
  exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hu) hv) 2)

private lemma phiU_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < phiU u v := by
  unfold phiU
  rcases le_total v u with hle | hge
  · rw [max_eq_right (sub_nonpos.mpr hle)]; nlinarith [sq_pos_of_pos hv]
  · rw [max_eq_left (sub_nonneg.mpr hge)]; nlinarith

private lemma phiU_supporting_line {u v₀ w : ℝ} :
    phiU u v₀ + 2 * min v₀ u * (w - v₀) ≤ phiU u w := by
  unfold phiU
  rcases le_total v₀ u with hv | hv <;> rcases le_total w u with hw' | hw'
  · rw [min_eq_left hv, max_eq_right (sub_nonpos.mpr hv), max_eq_right (sub_nonpos.mpr hw')]
    nlinarith [sq_nonneg (w - v₀)]
  · rw [min_eq_left hv, max_eq_right (sub_nonpos.mpr hv), max_eq_left (sub_nonneg.mpr hw')]
    nlinarith [sq_nonneg (u - v₀), mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hw')]
  · rw [min_eq_right hv, max_eq_left (sub_nonneg.mpr hv), max_eq_right (sub_nonpos.mpr hw')]
    nlinarith [sq_nonneg (w - u)]
  · rw [min_eq_right hv, max_eq_left (sub_nonneg.mpr hv), max_eq_left (sub_nonneg.mpr hw')]
    nlinarith

private lemma integral_phiU_radial {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => phiU u (t ^ 3 * a) / t ^ 5) (Ioi (0 : ℝ)) volume ∧
    (∫ t in Ioi (0 : ℝ), phiU u (t ^ 3 * a) / t ^ 5) = (9 / 4 : ℝ) * a ^ (4 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by
  set t₀ : ℝ := (u / a) ^ (1 / 3 : ℝ)
  have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos (div_pos hu ha) _
  have ht₀_cube : t₀ ^ 3 = u / a := by
    dsimp [t₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hu ha).le]
    norm_num
  have hmul_cube : t₀ ^ 3 * a = u := by rw [ht₀_cube]; field_simp [ha.ne']
  have h1_int : IntegrableOn (fun t : ℝ => phiU u (t ^ 3 * a) / t ^ 5) (Ioc (0 : ℝ) t₀) volume := by
    have heq : EqOn (fun t : ℝ => phiU u (t ^ 3 * a) / t ^ 5) (fun t => a ^ 2 * t) (Ioc 0 t₀) := by
      intro t ht
      have hle : t ^ 3 * a ≤ u := by
        calc t ^ 3 * a ≤ t₀ ^ 3 * a :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 3) ha.le
          _ = u := hmul_cube
      dsimp [phiU]
      rw [max_eq_right (sub_nonpos.mpr hle)]
      have htne : t ≠ 0 := ht.1.ne'
      field_simp [htne]; ring
    exact ((continuous_id.const_mul (a ^ 2)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun heq.symm measurableSet_Ioc
  have h2_int : IntegrableOn (fun t : ℝ => phiU u (t ^ 3 * a) / t ^ 5) (Ioi t₀) volume := by
    have heq : EqOn (fun t : ℝ => phiU u (t ^ 3 * a) / t ^ 5)
        (fun t => 2 * u * a * t ^ (-2 : ℝ) - u ^ 2 * t ^ (-5 : ℝ)) (Ioi t₀) := by
      intro t ht
      have htpos : 0 < t := ht₀.trans ht
      have hge : u ≤ t ^ 3 * a := by
        calc u = t₀ ^ 3 * a := hmul_cube.symm
          _ ≤ t ^ 3 * a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₀.le ht.le 3) ha.le
      dsimp [phiU]
      rw [max_eq_left (sub_nonneg.mpr hge),
        show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le, Real.rpow_natCast],
        show t ^ (-5 : ℝ) = (t ^ 5)⁻¹ by
          rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le, Real.rpow_natCast]]
      field_simp [htpos.ne']; ring
    have hi2 := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht₀).const_mul (2 * u * a)
    have hi5 := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) ht₀).const_mul (u ^ 2)
    have hsub : IntegrableOn (fun t => 2 * u * a * t ^ (-2 : ℝ) - u ^ 2 * t ^ (-5 : ℝ)) (Ioi t₀) volume :=
      hi2.sub hi5
    exact hsub.congr_fun heq.symm measurableSet_Ioi
  have hunion : Ioi (0 : ℝ) = Ioc 0 t₀ ∪ Ioi t₀ := (Ioc_union_Ioi_eq_Ioi ht₀.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) t₀) (Ioi t₀) :=
    disjoint_iff_inter_eq_empty.mpr (by ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioi,
      mem_empty_iff_false, iff_false, not_and]; intro h1 h2; linarith [h1.2])
  have hall : IntegrableOn (fun t : ℝ => phiU u (t ^ 3 * a) / t ^ 5) (Ioi (0 : ℝ)) volume := by
    rw [hunion]; exact h1_int.union h2_int
  refine ⟨hall, ?_⟩
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi h1_int h2_int]
  have hval1 : (∫ t in Ioc (0 : ℝ) t₀, phiU u (t ^ 3 * a) / t ^ 5) = (1 / 2 : ℝ) * a ^ 2 * t₀ ^ 2 := by
    have heq : EqOn (fun t : ℝ => phiU u (t ^ 3 * a) / t ^ 5) (fun t => a ^ 2 * t) (Ioc 0 t₀) := by
      intro t ht
      have hle : t ^ 3 * a ≤ u :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 3) ha.le).trans_eq hmul_cube
      dsimp [phiU]; rw [max_eq_right (sub_nonpos.mpr hle)]
      field_simp [ht.1.ne']; ring
    rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le ht₀.le,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  have hval2 : (∫ t in Ioi t₀, phiU u (t ^ 3 * a) / t ^ 5) =
      2 * u * a * t₀⁻¹ - u ^ 2 / (4 * t₀ ^ 4) := by
    have heq : EqOn (fun t : ℝ => phiU u (t ^ 3 * a) / t ^ 5)
        (fun t => 2 * u * a * t ^ (-2 : ℝ) - u ^ 2 * t ^ (-5 : ℝ)) (Ioi t₀) := by
      intro t ht
      have htpos : 0 < t := ht₀.trans ht
      have hge : u ≤ t ^ 3 * a :=
        hmul_cube.symm.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₀.le ht.le 3) ha.le)
      dsimp [phiU]
      rw [max_eq_left (sub_nonneg.mpr hge),
        show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le, Real.rpow_natCast],
        show t ^ (-5 : ℝ) = (t ^ 5)⁻¹ by
          rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le, Real.rpow_natCast]]
      field_simp [htpos.ne']; ring
    have hi2 := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht₀).const_mul (2 * u * a)
    have hi5 := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) ht₀).const_mul (u ^ 2)
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hi2 hi5,
      integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht₀,
      integral_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) ht₀]
    have hp1 : t₀ ^ ((-2 : ℝ) + 1) = t₀⁻¹ := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    have hp4 : t₀ ^ ((-5 : ℝ) + 1) = (t₀ ^ 4)⁻¹ := by
      rw [show (-5 : ℝ) + 1 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht₀.le, Real.rpow_natCast]
    rw [hp1, hp4]
    field_simp [ht₀.ne']
    ring
  rw [hval1, hval2]
  -- Simplify everything to a^(4/3) * u^(2/3)
  have ht₀2 : a ^ 2 * t₀ ^ 2 = a ^ (4 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by
    dsimp [t₀]
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (div_pos hu ha).le,
      Real.div_rpow hu.le ha.le, Nat.cast_ofNat, show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num]
    have hdiv : a ^ 2 / a ^ (2 / 3 : ℝ) = a ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_sub ha]; norm_num
    calc a ^ 2 * (u ^ (2 / 3 : ℝ) / a ^ (2 / 3 : ℝ)) = (a ^ 2 / a ^ (2 / 3 : ℝ)) * u ^ (2 / 3 : ℝ) := by ring
      _ = a ^ (4 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by rw [hdiv]
  have ht₀1 : u * a * t₀⁻¹ = a ^ (4 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by
    have h2 : u * a * t₀⁻¹ = a ^ 2 * t₀ ^ 2 := by
      have h3 : u * a = a ^ 2 * t₀ ^ 3 := by rw [ht₀_cube]; field_simp [ha.ne']
      rw [h3]; field_simp [ht₀.ne']
    rw [h2, ht₀2]
  have ht₀4 : u ^ 2 / t₀ ^ 4 = a ^ (4 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by
    have h2 : u ^ 2 / t₀ ^ 4 = a ^ 2 * t₀ ^ 2 := by
      have h3 : u = t₀ ^ 3 * a := hmul_cube.symm
      rw [h3]; field_simp [ht₀.ne']
    rw [h2, ht₀2]
  calc
    1 / 2 * a ^ 2 * t₀ ^ 2 + (2 * u * a * t₀⁻¹ - u ^ 2 / (4 * t₀ ^ 4))
      = 1 / 2 * (a ^ 2 * t₀ ^ 2) + 2 * (u * a * t₀⁻¹) - 1 / 4 * (u ^ 2 / t₀ ^ 4) := by ring
    _ = 9 / 4 * a ^ (4 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by rw [ht₀2, ht₀1, ht₀4]; ring

private lemma hasDerivAt_max_sub_sq (M s : ℝ) :
    HasDerivAt (fun x : ℝ => max (M - x) 0 ^ 2) (-2 * max (M - s) 0) s := by
  have h1 : ∀ a : ℝ, HasDerivAt (fun x : ℝ => max x 0 ^ 2) (2 * max a 0) a := by
    intro a
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · rw [max_eq_right hlt.le, mul_zero]
      refine (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with x hx
      rw [max_eq_right (le_of_lt hx)]; ring
    · simp only [max_self, mul_zero]
      have hL : HasDerivWithinAt (fun x : ℝ => max x 0 ^ 2) 0 (Iic 0) 0 :=
        (hasDerivAt_const (0 : ℝ) 0).hasDerivWithinAt.congr
          (fun x hx => by rw [max_eq_right hx]; ring) (by simp)
      have hsq0 : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)
      have hR : HasDerivWithinAt (fun x : ℝ => max x 0 ^ 2) 0 (Ici 0) 0 :=
        hsq0.hasDerivWithinAt.congr
          (fun x hx => by rw [max_eq_left hx]) (by simp)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      exact hL.union hR
    · rw [max_eq_left hgt.le]
      have hsqa : HasDerivAt (fun x : ℝ => x ^ 2) (2 * a) a := (hasDerivAt_pow 2 a).congr_deriv (by simp)
      refine hsqa.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      rw [max_eq_left (le_of_lt hx)]
  have hlin : HasDerivAt (fun x : ℝ => M - x) (-1) s := by
    exact (((hasDerivAt_const s M).sub (hasDerivAt_id s)).congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_deriv (by norm_num)
  exact ((h1 (M - s)).comp s hlin).congr_deriv (by ring)

/-! ### Main proof of `L7Statement` -/

set_option maxHeartbeats 600000 in
/-- Proof of `L7Statement` from `L3Statement`, `L4Statement`, `L5Statement`, and `L6Statement`. -/
theorem l7_of (h3 : L3Statement) (h4 : L4Statement) (h5 : L5Statement) (h6 : L6Statement) :
    L7Statement := by
  intro h C A hh
  set m := raw.mass h
  set z := raw.Z h
  set b₁ := raw.B1 h
  set b₂ := raw.B h
  have hm_pos : 0 < m := positiveDensity_mass_pos hh
  have hh_int : Integrable h ν := positiveDensity_integrable hh
  have hpow_int : Integrable (fun y => h y ^ (4 / 3 : ℝ)) ν := positiveDensity_power_integrable hh
  have hS_Icc : ∀ u y, raw.S h u y ∈ Icc 0 C := (h4 hh).2.2.2.2.2.2.2.2.1
  have hq_unif := (h4 hh).2.2.2.2.2.2.2.2.2.1
  -- Helper: given a₀ ∈ (0, m), obtain R ≥ 1 with 3A/(5R^5) < a₀
  have exists_R : ∀ a₀ : ℝ, 0 < a₀ → ∃ R : ℝ, 1 ≤ R ∧ 3 * A / (5 * R ^ 5) < a₀ := by
    intro a₀ ha₀
    refine ⟨max 1 (1 + 3 * A / (5 * a₀)), le_max_left _ _, ?_⟩
    set R := max 1 (1 + 3 * A / (5 * a₀))
    have hR1 : 1 ≤ R := le_max_left _ _
    have hRgt : 3 * A / (5 * a₀) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hR5 : R ≤ R ^ 5 := by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ 5 := pow_le_pow_right₀ hR1 (by norm_num)
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 5 * R ^ 5)]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 5 * a₀)] at hRgt
    nlinarith
  -- Monotonicity of r and antitonicity of q on Ioo 0 m
  have hr_mono : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Ioo 0 m → s₂ ∈ Ioo 0 m → s₁ ≤ s₂ →
      ∀ y, raw.r h s₁ y ≤ raw.r h s₂ y := by
    intro s₁ s₂ hs₁ hs₂ hle y
    have hM1 := ((h4 hh).2.2.1 s₁ hs₁ y).2.2.2.2.1
    have hM2 := ((h4 hh).2.2.1 s₂ hs₂ y).2.2.2.2.1
    have hr1 := ((h4 hh).2.2.1 s₁ hs₁ y).2.2.2.1
    have hr2 := ((h4 hh).2.2.1 s₂ hs₂ y).2.2.2.1
    by_contra hgt; push Not at hgt
    have hlt : raw.M h y (raw.r h s₂ y) < raw.M h y (raw.r h s₁ y) := ((h4 hh).1 y).1 hr2 hr1 hgt
    rw [hM1, hM2] at hlt
    linarith
  have hq_anti : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → s₁ ≤ s₂ → ∀ y, raw.q h s₂ y ≤ raw.q h s₁ y := by
    intro s₁ s₂ hs₁ hle y
    by_cases h2m : s₂ < m
    · have hs₁_mem : s₁ ∈ Ioo 0 m := ⟨hs₁, hle.trans_lt h2m⟩
      have hs₂_mem : s₂ ∈ Ioo 0 m := ⟨hs₁.trans_le hle, h2m⟩
      unfold Units.q
      rw [ite_eq_left hs₁_mem, ite_eq_left hs₂_mem]
      exact inv_anti₀ ((h4 hh).2.2.1 s₁ hs₁_mem y).2.2.2.1 (hr_mono hs₁_mem hs₂_mem hle y)
    · rw [((h4 hh).2.2.2.2.2.1 s₂ (le_of_not_gt h2m) y).1]
      unfold Units.q
      split_ifs with hs₁_mem
      · exact inv_nonneg.mpr ((h4 hh).2.2.1 s₁ hs₁_mem y).2.2.2.1.le
      · exact le_rfl
  -- Part 1: For all u ≥ 0, WeakPair, Represents raw (z u) (∇ (psi u)), Integrable (h * psi u),
  --         and ‖z u‖^2 ≤ 2 m C^(1/3) u^(2/3)
  have hweak_U : ∀ u : ℝ, 0 ≤ u →
      (∀ w d₀ d₁, ContDiff ℝ 1 w → FieldDecay w d₀ d₁ → WeakPair (raw.U h u) (h - raw.S h u) w) ∧
      MemLp (∇ (raw.U h u)) 2 ν ∧
      raw.energy (h - raw.S h u) = (1 / 6 : ℝ) * ∫ y, ‖∇ (raw.U h u) y‖ ^ 2 ∂ν := by
    intro u hu
    have h6u := (h6 hh).2.2 u hu
    have hk_int : Integrable (h - raw.S h u) ν := hh_int.sub h6u.2.1.1
    have hk_bdd : ∃ B : ℝ, ∀ᵐ y ∂ν, |(h - raw.S h u) y| ≤ B := by
      refine ⟨C, ae_of_all _ fun y => ?_⟩
      have hhy : 0 < h y := hh.pos y
      have hhc : h y ≤ C := hh.bounded y
      have hSy := hS_Icc u y
      change |h y - raw.S h u y| ≤ C
      rw [abs_le]; exact ⟨by linarith [hSy.2], by linarith [hSy.1]⟩
    have hlap : ∀ y, (h - raw.S h u) y = -OneSided.S.testLaplacian (raw.U h u) y / 3 := by
      intro y
      have hpsi_eq : raw.psi h u = fun z => (2 / 3 : ℝ) * raw.U h u z := rfl
      have hl := (h6u.2.2.2.2.2 y).2.1
      rw [hpsi_eq, testLaplacian_const_mul h6u.1 (2 / 3 : ℝ) y] at hl
      change h y - raw.S h u y = _
      linarith
    have h5_1 := (h5 (h6u.1.of_le (by norm_num)) h6u.2.2.2.2.1).1 h6u.1 hlap hk_int hk_bdd
    have h5_2 := (h5 (h6u.1.of_le (by norm_num)) h6u.2.2.2.2.1).2 hk_int h5_1.2.2
    have h5_en := h5_2.2 hk_bdd h6u.2.2.2.1
    exact ⟨h5_2.1, h5_en.2.1, h5_en.2.2.2⟩
  have hgrad_psi_eq : ∀ u : ℝ, 0 ≤ u → ∀ y,
      ∇ (raw.psi h u) y = (2 / 3 : ℝ) • ∇ (raw.U h u) y := by
    intro u hu y
    have h6u := (h6 hh).2.2 u hu
    have hd : HasGradientAt (raw.U h u) (∇ (raw.U h u) y) y :=
      (h6u.1.differentiable (by norm_num) y).hasGradientAt
    have hmul : HasGradientAt (fun z => (2 / 3 : ℝ) * raw.U h u z) ((2 / 3 : ℝ) • ∇ (raw.U h u) y) y := by
      rw [hasGradientAt_iff_hasFDerivAt] at hd ⊢
      exact (hd.const_mul (2 / 3 : ℝ)).congr_fderiv (by ext v; simp)
    exact hmul.gradient
  have hrep_z : ∀ u : ℝ, 0 ≤ u → Represents raw (z u) (∇ (raw.psi h u)) := by
    intro u hu
    have hmemU := (hweak_U u hu).2.1
    have hmem : MemLp (∇ (raw.psi h u)) 2 ν := by
      have heq : ∇ (raw.psi h u) = fun y => (2 / 3 : ℝ) • ∇ (raw.U h u) y :=
        funext (hgrad_psi_eq u hu)
      rw [heq]; exact hmemU.const_smul (2 / 3 : ℝ)
    exact represents_field hmem
  have hhpsi_int : ∀ u : ℝ, 0 ≤ u → Integrable (fun y => h y * raw.psi h u y) ν := by
    intro u hu
    have h6u := (h6 hh).2.2 u hu
    have hcont : Continuous (fun y => h y * raw.psi h u y) :=
      hh.smooth.continuous.mul (h6u.1.continuous.const_mul (2 / 3 : ℝ))
    refine (hh_int.const_mul (C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ))).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have hpb := (h6u.2.2.2.2.2 y).2.2.2.2.1
    rw [Real.norm_of_nonneg (mul_nonneg (hh.pos y).le hpb.1)]
    calc h y * raw.psi h u y ≤ h y * (C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpb.2 (hh.pos y).le
      _ = C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) * h y := mul_comm _ _
  have hz_bound1 : ∀ u : ℝ, 0 ≤ u → ‖z u‖ ^ 2 ≤ 2 * m * C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by
    intro u hu
    have h6u := (h6 hh).2.2 u hu
    have hwp := (hweak_U u hu).1 (raw.U h u) (greenBound m A 1) (greenBound m A 2)
      (h6u.1.of_le (by norm_num)) h6u.2.2.2.2.1
    have hnorm : ‖z u‖ ^ 2 = 2 * ∫ y, (h y - raw.S h u y) * raw.psi h u y ∂ν := by
      rw [represents_norm_sq_eq (hrep_z u hu)]
      have h1 : (∫ y, ‖∇ (raw.psi h u) y‖ ^ 2 ∂ν) =
          (4 / 9 : ℝ) * ∫ y, inner ℝ (∇ (raw.U h u) y) (∇ (raw.U h u) y) ∂ν := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [hgrad_psi_eq u hu y, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
          mul_pow, real_inner_self_eq_norm_sq]; ring
      rw [h1, hwp.2.2, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change ((4 / 9 : ℝ) * 3) * ((h y - raw.S h u y) * raw.U h u y) =
        2 * ((h y - raw.S h u y) * ((2 / 3 : ℝ) * raw.U h u y))
      ring
    rw [hnorm]
    have hSpsi_int : Integrable (fun y => raw.S h u y * raw.psi h u y) ν := by
      have hS_aem : AEStronglyMeasurable (raw.S h u) ν := h6u.2.1.1.aestronglyMeasurable
      have hpsi_cont : Continuous (raw.psi h u) := h6u.1.continuous.const_mul (2 / 3 : ℝ)
      refine (h6u.2.1.1.const_mul (C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ))).mono'
        (hS_aem.mul hpsi_cont.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
      have hpb := (h6u.2.2.2.2.2 y).2.2.2.2.1
      have hSb := hS_Icc u y
      rw [Real.norm_of_nonneg (mul_nonneg hSb.1 hpb.1)]
      calc raw.S h u y * raw.psi h u y ≤ raw.S h u y * (C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpb.2 hSb.1
        _ = C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) * raw.S h u y := mul_comm _ _
    have hsub_eq : (∫ y, (h y - raw.S h u y) * raw.psi h u y ∂ν) =
        (∫ y, h y * raw.psi h u y ∂ν) - ∫ y, raw.S h u y * raw.psi h u y ∂ν := by
      have hrw : (fun y => (h y - raw.S h u y) * raw.psi h u y) =
          fun y => h y * raw.psi h u y - raw.S h u y * raw.psi h u y := by ext y; ring
      rw [hrw, integral_sub (hhpsi_int u hu) hSpsi_int]
    have hSnn : 0 ≤ ∫ y, raw.S h u y * raw.psi h u y ∂ν :=
      integral_nonneg fun y => mul_nonneg (hS_Icc u y).1
        ((h6u.2.2.2.2.2 y).2.2.2.2.1).1
    have hhle : (∫ y, h y * raw.psi h u y ∂ν) ≤ m * (C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ)) := by
      have h1 := integral_mono (hhpsi_int u hu) (hh_int.mul_const (C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ)))
        (fun y => mul_le_mul_of_nonneg_left ((h6u.2.2.2.2.2 y).2.2.2.2.1).2 (hh.pos y).le)
      rwa [integral_mul_const] at h1
    rw [hsub_eq]; linarith
  -- Zero traces of z and b₁
  have hz0 : z 0 = 0 := by
    have h0 := hz_bound1 0 le_rfl
    rw [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), mul_zero] at h0
    have hsq0 : ‖z 0‖ ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hb₁0 : b₁ 0 = 0 := by
    have hpsi0 : ∀ y, raw.psi h 0 y = 0 := fun y => by
      have hb := ((h6 hh).2.2 0 le_rfl).2.2.2.2.2 y |>.2.2.2.2.1
      rw [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), mul_zero] at hb
      exact le_antisymm hb.2 hb.1
    dsimp [b₁]; unfold Units.B1
    simp [hpsi0, show raw.Z h 0 = 0 from hz0]
  -- Part 2: Second endpoint estimate ‖z m - z u‖^2 ≤ (10/3) C^(1/3) (m - u)^(5/3)
  have hz_bound2 : ∀ u ∈ Icc 0 m, ‖z m - z u‖ ^ 2 ≤ (10 / 3 : ℝ) * C ^ (1 / 3 : ℝ) * (m - u) ^ (5 / 3 : ℝ) := by
    intro u hu
    have h6m := (h6 hh).2.2 m hm_pos.le
    have h6u := (h6 hh).2.2 u hu.1
    let φ : R3 → ℝ := fun y => raw.U h m y - raw.U h u y
    have hφ_cd2 : ContDiff ℝ 2 φ := h6m.1.sub h6u.1
    have hφ_grad : ∀ y, ∇ φ y = ∇ (raw.U h m) y - ∇ (raw.U h u) y := by
      intro y
      have hdm := (h6m.1.differentiable (by norm_num) y).hasGradientAt
      have hdu := (h6u.1.differentiable (by norm_num) y).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt] at hdm hdu
      exact (hasGradientAt_iff_hasFDerivAt.mpr
        ((hdm.sub hdu).congr_fderiv (by ext v; simp))).gradient
    have hφ_dec : FieldDecay φ (2 * greenBound m A 1) (2 * greenBound m A 2) := by
      intro y
      have hdm := h6m.2.2.2.2.1 y
      have hdu := h6u.2.2.2.2.1 y
      refine ⟨?_, ?_⟩
      · calc |raw.U h m y - raw.U h u y| ≤ |raw.U h m y| + |raw.U h u y| := abs_sub _ _
          _ ≤ greenBound m A 1 / (1 + ‖y‖) + greenBound m A 1 / (1 + ‖y‖) := add_le_add hdm.1 hdu.1
          _ = 2 * greenBound m A 1 / (1 + ‖y‖) := by ring
      · rw [hφ_grad y]
        calc ‖∇ (raw.U h m) y - ∇ (raw.U h u) y‖
            ≤ ‖∇ (raw.U h m) y‖ + ‖∇ (raw.U h u) y‖ := norm_sub_le _ _
          _ ≤ greenBound m A 2 / (1 + ‖y‖) ^ 2 + greenBound m A 2 / (1 + ‖y‖) ^ 2 := add_le_add hdm.2 hdu.2
          _ = 2 * greenBound m A 2 / (1 + ‖y‖) ^ 2 := by ring
    have hφ_lap : ∀ y, raw.S h u y = -OneSided.S.testLaplacian φ y / 3 := by
      intro y
      have hlm := (h6m.2.2.2.2.2 y).2.1
      have hlu := (h6u.2.2.2.2.2 y).2.1
      have hSm0 : raw.S h m y = 0 := ((h4 hh).2.2.2.2.2.1 m le_rfl y).2
      have hpsi_m : raw.psi h m = fun z => (2 / 3 : ℝ) * raw.U h m z := rfl
      have hpsi_u : raw.psi h u = fun z => (2 / 3 : ℝ) * raw.U h u z := rfl
      rw [hpsi_m, testLaplacian_const_mul h6m.1 (2 / 3 : ℝ) y, hSm0, sub_zero] at hlm
      rw [hpsi_u, testLaplacian_const_mul h6u.1 (2 / 3 : ℝ) y] at hlu
      rw [testLaplacian_sub h6m.1 h6u.1 y]
      linarith
    have hS_bdd : ∃ B : ℝ, ∀ᵐ y ∂ν, |raw.S h u y| ≤ B :=
      ⟨C, ae_of_all _ fun y => by
        have hSy := hS_Icc u y
        rw [abs_of_nonneg hSy.1]; exact hSy.2⟩
    have h5_1 := (h5 (hφ_cd2.of_le (by norm_num)) hφ_dec).1 hφ_cd2 hφ_lap h6u.2.1.1 hS_bdd
    have h5_2 := (h5 (hφ_cd2.of_le (by norm_num)) hφ_dec).2 h6u.2.1.1 h5_1.2.2
    have hwp := h5_2.1 φ (2 * greenBound m A 1) (2 * greenBound m A 2) (hφ_cd2.of_le (by norm_num)) hφ_dec
    have hnorm : ‖z m - z u‖ ^ 2 = (4 / 3 : ℝ) * ∫ y, raw.S h u y * raw.pot (raw.S h u) y ∂ν := by
      have hrep_diff := represents_sub (hrep_z m hm_pos.le) (hrep_z u hu.1)
      rw [represents_norm_sq_eq hrep_diff]
      have h1 : (∫ y, ‖∇ (raw.psi h m) y - ∇ (raw.psi h u) y‖ ^ 2 ∂ν) =
          (4 / 9 : ℝ) * ∫ y, inner ℝ (∇ φ y) (∇ φ y) ∂ν := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [hgrad_psi_eq m hm_pos.le y, hgrad_psi_eq u hu.1 y, ← smul_sub, ← hφ_grad y,
          norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), mul_pow,
          real_inner_self_eq_norm_sq]; ring
      rw [h1, hwp.2.2, h5_1.2.1]
      ring
    rw [hnorm]
    have hmass_S : raw.mass (raw.S h u) = m - u := by
      unfold Units.mass
      rw [h6u.2.1.2, max_eq_left (sub_nonneg.mpr hu.2)]
    have hpot_bnd : ∀ y, raw.pot (raw.S h u) y ≤ (5 / 2 : ℝ) * C ^ (1 / 3 : ℝ) * (m - u) ^ (2 / 3 : ℝ) := by
      intro y
      rw [← hmass_S]
      exact raw_pot_le_five_halves (fun x => (hS_Icc u x).1)
        (fun x => (hS_Icc u x).2) h6u.2.1.1 y
    have hint_Spot : Integrable (fun y => raw.S h u y * raw.pot (raw.S h u) y) ν := by
      rw [← h5_1.2.1]; exact hwp.1
    have hle_int := integral_mono hint_Spot
      (h6u.2.1.1.mul_const ((5 / 2 : ℝ) * C ^ (1 / 3 : ℝ) * (m - u) ^ (2 / 3 : ℝ)))
      (fun y => mul_le_mul_of_nonneg_left (hpot_bnd y) (hS_Icc u y).1)
    rw [integral_mul_const, show (∫ y, raw.S h u y ∂ν) = m - u from hmass_S] at hle_int
    have hpow53 : (m - u) * (m - u) ^ (2 / 3 : ℝ) = (m - u) ^ (5 / 3 : ℝ) := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr hu.2) with h0 | hpos
      · rw [← h0]; norm_num
      · rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add hpos, Real.rpow_one]
    calc
      (4 / 3 : ℝ) * ∫ y, raw.S h u y * raw.pot (raw.S h u) y ∂ν
        ≤ (4 / 3 : ℝ) * ((m - u) * ((5 / 2 : ℝ) * C ^ (1 / 3 : ℝ) * (m - u) ^ (2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hle_int (by norm_num)
      _ = (10 / 3 : ℝ) * C ^ (1 / 3 : ℝ) * ((m - u) * (m - u) ^ (2 / 3 : ℝ)) := by ring
      _ = (10 / 3 : ℝ) * C ^ (1 / 3 : ℝ) * (m - u) ^ (5 / 3 : ℝ) := by rw [hpow53]
  -- Part 3: Constancy on [m, ∞)
  have hconst_ge_m : ∀ u, m ≤ u → z u = z m ∧ b₁ u = b₁ m ∧ b₂ u = b₂ m := by
    intro u hu
    have hpsi_eq : raw.psi h u = raw.psi h m := by
      ext y
      rw [(((h6 hh).2.2 u (hm_pos.le.trans hu)).2.2.2.2.2 y).2.2.2.2.2.2 hu |>.1,
        (((h6 hh).2.2 m hm_pos.le).2.2.2.2.2 y).2.2.2.2.2.2 le_rfl |>.1]
    have hz_eq : z u = z m := by dsimp [z]; unfold Units.Z; rw [hpsi_eq]
    have hb1_eq : b₁ u = b₁ m := by
      dsimp [b₁]; unfold Units.B1; rw [hpsi_eq, show raw.Z h u = raw.Z h m from hz_eq]
    have hb2_eq : b₂ u = b₂ m := by
      dsimp [b₂]; unfold Units.B
      rw [ite_eq_left (hm_pos.trans_le hu), ite_eq_left hm_pos]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_cylinder_pos] with p hp
      have hMle : raw.M h p.1 p.2 ≤ m :=
        (((h3 hh).2.2.2.2.2.2.1 p.2 hp.le).2.2 p.1).2.trans (min_le_right _ _)
      unfold Units.bKernel; dsimp only
      rw [max_eq_right (sub_nonpos.mpr (hMle.trans hu)), max_eq_right (sub_nonpos.mpr hMle)]
    exact ⟨hz_eq, hb1_eq, hb2_eq⟩
  -- Part 4: Integrability of q^4, q*S, and MemLp of ∇ q for all u > 0
  have hq_facts : ∀ u : ℝ, 0 < u →
      Represents raw (raw.field (∇ (raw.q h u))) (∇ (raw.q h u)) ∧
      Integrable (fun y => raw.q h u y ^ 4) ν ∧
      Integrable (fun y => raw.q h u y * raw.S h u y) ν := by
    intro u hu
    by_cases hum : u < m
    · obtain ⟨R, hR1, hRA⟩ := exists_R u hu
      have hq_cd : ContDiff ℝ 4 (raw.q h u) := (h4 hh).2.2.2.1 u ⟨hu, hum⟩
      have hq_dec := hq_unif u ⟨hu, hum⟩ R hR1 hRA u le_rfl
      set Q := qBound C u R
      have hQ_nn : 0 ≤ Q := le_trans (by norm_num) (le_max_left _ _)
      have hq4_int : Integrable (fun y => raw.q h u y ^ 4) ν := by
        refine (integrable_const_div_one_add_norm_pow (Q ^ 4) (n := 4) le_rfl).mono'
          (hq_cd.continuous.pow 4).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        have hqnn : 0 ≤ raw.q h u y := by
          unfold Units.q; rw [ite_eq_left ⟨hu, hum⟩]
          exact inv_nonneg.mpr ((h4 hh).2.2.1 u ⟨hu, hum⟩ y).2.2.2.1.le
        rw [Real.norm_of_nonneg (pow_nonneg hqnn 4)]
        calc raw.q h u y ^ 4 ≤ (Q / (1 + ‖y‖)) ^ 4 := pow_le_pow_left₀ hqnn (hq_dec y).1 4
          _ = Q ^ 4 / (1 + ‖y‖) ^ 4 := div_pow _ _ _
      have hgrad_mem : MemLp (∇ (raw.q h u)) 2 ν := by
        have hgc : Continuous (∇ (raw.q h u)) :=
          OneSided.S.gradient_continuous (hq_cd.of_le (by norm_num))
        rw [memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable]
        refine hq4_int.mono' (hgc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc ‖∇ (raw.q h u) y‖ ^ 2 ≤ (raw.q h u y ^ 2) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hq_dec y).2 2
          _ = raw.q h u y ^ 4 := by ring
      have hqS_int : Integrable (fun y => raw.q h u y * raw.S h u y) ν := by
        have hS_int := ((h6 hh).2.2 u hu.le).2.1.1
        refine (hS_int.const_mul Q).mono'
          (hq_cd.continuous.aestronglyMeasurable.mul hS_int.aestronglyMeasurable)
          (ae_of_all _ fun y => ?_)
        have hqnn : 0 ≤ raw.q h u y := by
          unfold Units.q; rw [ite_eq_left ⟨hu, hum⟩]
          exact inv_nonneg.mpr ((h4 hh).2.2.1 u ⟨hu, hum⟩ y).2.2.2.1.le
        have hSnn := (hS_Icc u y).1
        rw [Real.norm_of_nonneg (mul_nonneg hqnn hSnn)]
        have hqle : raw.q h u y ≤ Q := (hq_dec y).1.trans (div_le_self hQ_nn (by linarith [norm_nonneg y]))
        exact mul_le_mul_of_nonneg_right hqle hSnn
      exact ⟨represents_field hgrad_mem, hq4_int, hqS_int⟩
    · have hmu : m ≤ u := le_of_not_gt hum
      have hq0 : raw.q h u = 0 := funext fun y => ((h4 hh).2.2.2.2.2.1 u hmu y).1
      have hS0 : raw.S h u = 0 := funext fun y => ((h4 hh).2.2.2.2.2.1 u hmu y).2
      have hgrad0 : ∇ (raw.q h u) = 0 := by
        rw [hq0]; exact funext gradient_zero
      refine ⟨?_, ?_, ?_⟩
      · rw [hgrad0]; exact represents_field (MemLp.zero)
      · simp [hq0]
      · simp [hq0, hS0]
  -- Part 5: Pointwise charge derivative of y ↦ ∇ (raw.psi h s) y for s > 0 (including s = m)
  have hgrad_q_formula : ∀ s ∈ Ioo 0 m, ∀ y,
      (2 / 3 : ℝ) • ∇ (raw.q h s) y =
        (2 : ℝ) • ((raw.P h y (raw.r h s y))⁻¹ • sphereMoment h y (raw.r h s y)) := by
    intro s hs y
    set r := raw.r h s y
    have hr_pos : 0 < r := ((h4 hh).2.2.1 s hs y).2.2.2.1
    have hP_pos : 0 < raw.P h y r := ((h4 hh).2.2.1 s hs y).2.2.2.2.2.1
    have hgrad_r := ((h4 hh).2.2.1 s hs y).2.2.2.2.2.2.2.1
    have hV_eq := ((h3 hh).2.2.2.2.2.1 y r hr_pos).2.2.2.1
    have hq_eq : raw.q h s = fun z => (raw.r h s z)⁻¹ := by
      ext z; unfold Units.q; rw [ite_eq_left hs]
    have hgrad_q : ∇ (raw.q h s) y = ((r ^ 2)⁻¹ * (raw.P h y r)⁻¹) • raw.V h y r := by
      rw [hq_eq]
      rw [hasGradientAt_iff_hasFDerivAt] at hgrad_r
      have hinv := (hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt y hgrad_r
      have hgr : HasGradientAt (fun z => (raw.r h s z)⁻¹)
          (((r ^ 2)⁻¹ * (raw.P h y r)⁻¹) • raw.V h y r) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine hinv.congr_fderiv ?_
        ext v
        simp only [smul_apply, map_smul, smul_eq_mul]
        dsimp only [r]
        ring
      exact hgr.gradient
    rw [hgrad_q, hV_eq, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [hr_pos.ne', hP_pos.ne']
  -- Exact Lipschitz bound for s ↦ ∇ (raw.psi h s) y via the sphereMoment integral
  have hgrad_diff_int_le : ∀ (y : R3) {s t : ℝ}, s ∈ Ioo 0 m → t ∈ Ioo 0 m → s ≤ t →
      ‖∇ (raw.psi h t) y - ∇ (raw.psi h s) y‖ ≤ (2 / 3 : ℝ) * raw.q h s y ^ 2 * (t - s) := by
    intro y s t hs ht hst
    have hrs : 0 < raw.r h s y := ((h4 hh).2.2.1 s hs y).2.2.2.1
    have hrt : 0 < raw.r h t y := ((h4 hh).2.2.1 t ht y).2.2.2.1
    have hr_le : raw.r h s y ≤ raw.r h t y := hr_mono hs ht hst y
    have h6s := (((h6 hh).2.2 s hs.1.le).2.2.2.2.2 y).2.2.2.2.2.1 hs
    have h6t := (((h6 hh).2.2 t ht.1.le).2.2.2.2.2 y).2.2.2.2.2.1 ht
    have h3sm : Continuous (sphereMoment h y) :=
      ((h3 hh).2.1.continuous.comp ((continuous_const (y := y)).prodMk continuous_id)).congr fun s => by simp only [Function.comp_apply, id_eq]
    have hdiff_eq : ∇ (raw.psi h t) y - ∇ (raw.psi h s) y =
        (2 : ℝ) • ∫ r in Ioo (raw.r h s y) (raw.r h t y), sphereMoment h y r := by
      rw [h6t.2.2, h6s.2.2, ← smul_sub]
      congr 1
      have hunion : Ioo (0 : ℝ) (raw.r h t y) = Ioo 0 (raw.r h s y) ∪ Ico (raw.r h s y) (raw.r h t y) :=
        (Ioo_union_Ico_eq_Ioo hrs hr_le).symm
      have hdisj : Disjoint (Ioo (0 : ℝ) (raw.r h s y)) (Ico (raw.r h s y) (raw.r h t y)) :=
        disjoint_iff_inter_eq_empty.mpr (by ext r; simp only [mem_inter_iff, mem_Ioo, mem_Ico,
          mem_empty_iff_false, iff_false, not_and]; intro h1 h2; linarith [h1.2, h2])
      have hi1 : IntegrableOn (sphereMoment h y) (Ioo 0 (raw.r h s y)) volume := h6s.2.1
      have hi2 : IntegrableOn (sphereMoment h y) (Ico (raw.r h s y) (raw.r h t y)) volume :=
        h3sm.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
      rw [hunion, setIntegral_union hdisj measurableSet_Ico hi1 hi2,
        add_sub_cancel_left, integral_Ico_eq_integral_Ioo]
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hP_int : (∫ r in Ioo (raw.r h s y) (raw.r h t y), raw.P h y r) = t - s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr_le]
      have hderiv : ∀ r ∈ uIcc (raw.r h s y) (raw.r h t y), HasDerivAt (raw.M h y) (raw.P h y r) r := by
        intro r hr
        rw [uIcc_of_le hr_le] at hr
        exact ((h3 hh).2.2.2.2.2.1 y r (hrs.trans_le hr.1)).1
      have hsm_cont : Continuous (sphereMean h y) :=
        ((h3 hh).1.continuous.comp ((continuous_const (y := y)).prodMk continuous_id)).congr
          fun r => by simp only [Function.comp_apply, id_eq]
      have hPcont : ContinuousOn (raw.P h y) (Icc (raw.r h s y) (raw.r h t y)) := by
        have hc : ContinuousOn (fun r : ℝ => 3 * r ^ 2 * sphereMean h y r)
            (Icc (raw.r h s y) (raw.r h t y)) :=
          (continuousOn_const.mul (continuousOn_pow 2)).mul hsm_cont.continuousOn
        exact hc.congr fun r hr => ((h3 hh).2.2.2.2.2.1 y r (hrs.trans_le hr.1)).2.2.1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hPcont.intervalIntegrable_of_Icc hr_le),
        ((h4 hh).2.2.1 t ht y).2.2.2.2.1, ((h4 hh).2.2.1 s hs y).2.2.2.2.1]
    have hP_ion : IntegrableOn (raw.P h y) (Ioo (raw.r h s y) (raw.r h t y)) volume := by
      have hsm_cont : Continuous (sphereMean h y) :=
        ((h3 hh).1.continuous.comp ((continuous_const (y := y)).prodMk continuous_id)).congr
          fun r => by simp only [Function.comp_apply, id_eq]
      have hPcont : ContinuousOn (raw.P h y) (Icc (raw.r h s y) (raw.r h t y)) := by
        have hc : ContinuousOn (fun r : ℝ => 3 * r ^ 2 * sphereMean h y r)
            (Icc (raw.r h s y) (raw.r h t y)) :=
          (continuousOn_const.mul (continuousOn_pow 2)).mul hsm_cont.continuousOn
        exact hc.congr fun r hr => ((h3 hh).2.2.2.2.2.1 y r (hrs.trans_le hr.1)).2.2.1
      exact hPcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnorm_le : ‖∫ r in Ioo (raw.r h s y) (raw.r h t y), sphereMoment h y r‖ ≤
        (raw.q h s y ^ 2 / 3) * (t - s) := by
      calc
        ‖∫ r in Ioo (raw.r h s y) (raw.r h t y), sphereMoment h y r‖
          ≤ ∫ r in Ioo (raw.r h s y) (raw.r h t y), ‖sphereMoment h y r‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioo (raw.r h s y) (raw.r h t y), (raw.q h s y ^ 2 / 3) * raw.P h y r := by
            refine setIntegral_mono_on
              (h3sm.norm.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
              (hP_ion.const_mul _) measurableSet_Ioo fun r hr => ?_
            have hr0 : 0 < r := hrs.trans hr.1
            have h3r := (h3 hh).2.2.2.2.2.1 y r hr0
            have hVlt : ‖raw.V h y r‖ < raw.P h y r := h3r.2.2.2.2.1
            have hPpos : 0 < raw.P h y r := (norm_nonneg _).trans_lt hVlt
            have hsm_le : ‖sphereMoment h y r‖ ≤ raw.P h y r / (3 * r ^ 2) := by
              have hV_norm : ‖raw.V h y r‖ = 3 * r ^ 2 * ‖sphereMoment h y r‖ := by
                rw [h3r.2.2.2.1, norm_smul, Real.norm_of_nonneg (by positivity)]
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * r ^ 2)]
              linarith
            have hr2_le : (r ^ 2)⁻¹ ≤ raw.q h s y ^ 2 := by
              unfold Units.q; rw [ite_eq_left hs, inv_pow]
              exact inv_anti₀ (sq_pos_of_pos hrs) (pow_le_pow_left₀ hrs.le hr.1.le 2)
            calc ‖sphereMoment h y r‖ ≤ (r ^ 2)⁻¹ * (raw.P h y r / 3) := by
                  convert hsm_le using 1; ring
              _ ≤ raw.q h s y ^ 2 * (raw.P h y r / 3) :=
                  mul_le_mul_of_nonneg_right hr2_le (by positivity)
              _ = (raw.q h s y ^ 2 / 3) * raw.P h y r := by ring
        _ = (raw.q h s y ^ 2 / 3) * (t - s) := by rw [integral_const_mul, hP_int]
    linarith
  have hgrad_cont_m : ∀ y : R3, Tendsto (fun s => ∇ (raw.psi h s) y) (𝓝[<] m) (𝓝 (∇ (raw.psi h m) y)) := by
    intro y
    have hsm_int : IntegrableOn (sphereMoment h y) (Ioi (0 : ℝ)) volume :=
      ((((h6 hh).2.2 m hm_pos.le).2.2.2.2.2 y).2.2.2.2.2.2 le_rfl).2.1
    have hlim_int : Tendsto (fun R : ℝ => ∫ t in Ioo (0 : ℝ) R, sphereMoment h y t)
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), sphereMoment h y t)) := by
      have heq : ∀ R : ℝ, (∫ t in Ioo (0 : ℝ) R, sphereMoment h y t) =
          ∫ t in Ioi (0 : ℝ), (Iio R).indicator (sphereMoment h y) t := fun R => by
        rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
      simp_rw [heq]
      refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖sphereMoment h y t‖)
        (Eventually.of_forall fun R => hsm_int.aestronglyMeasurable.indicator measurableSet_Iio)
        (Eventually.of_forall fun R => ae_of_all _ fun t => norm_indicator_le_norm_self _ _)
        hsm_int.norm ?_
      refine ae_of_all _ fun t => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop t] with R hR
      exact (indicator_of_mem (show t ∈ Iio R from hR) _).symm
    have hcomp := (hlim_int.comp ((h4 hh).1 y).2.2.2).const_smul (2 : ℝ)
    rw [← ((((h6 hh).2.2 m hm_pos.le).2.2.2.2.2 y).2.2.2.2.2.2 le_rfl).2.2] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hm_pos), self_mem_nhdsWithin] with s hs0 hsm
    exact ((((h6 hh).2.2 s (le_of_lt hs0)).2.2.2.2.2 y).2.2.2.2.2.1 ⟨hs0, hsm⟩).2.2.symm
  have hgrad_diff_m_le : ∀ (y : R3) {s : ℝ}, s ∈ Ioo 0 m →
      ‖∇ (raw.psi h m) y - ∇ (raw.psi h s) y‖ ≤ (2 / 3 : ℝ) * raw.q h s y ^ 2 * (m - s) := by
    intro y s hs
    have hlhs : Tendsto (fun t => ‖∇ (raw.psi h t) y - ∇ (raw.psi h s) y‖) (𝓝[<] m)
        (𝓝 ‖∇ (raw.psi h m) y - ∇ (raw.psi h s) y‖) :=
      ((hgrad_cont_m y).sub tendsto_const_nhds).norm
    have hrhs : Tendsto (fun t => (2 / 3 : ℝ) * raw.q h s y ^ 2 * (t - s)) (𝓝[<] m)
        (𝓝 ((2 / 3 : ℝ) * raw.q h s y ^ 2 * (m - s))) :=
      tendsto_const_nhds.mul ((by fun_prop : Continuous fun t : ℝ => t - s).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs.2), self_mem_nhdsWithin] with t hts htm
    exact hgrad_diff_int_le y hs ⟨hs.1.trans hts, htm⟩ hts.le
  have hgrad_lip : ∀ (y : R3) {a₀ s₁ s₂ : ℝ}, a₀ ∈ Ioo 0 m → a₀ ≤ s₁ → a₀ ≤ s₂ →
      ‖∇ (raw.psi h s₂) y - ∇ (raw.psi h s₁) y‖ ≤ (2 / 3 : ℝ) * raw.q h a₀ y ^ 2 * |s₂ - s₁| := by
    intro y a₀ s₁ s₂ ha₀ hs₁ hs₂
    -- Reduce to ordered pair with min · m
    have hclamp : ∀ s, a₀ ≤ s → ∇ (raw.psi h s) y = ∇ (raw.psi h (min s m)) y := by
      intro s hs
      rcases le_total s m with hle | hge
      · rw [min_eq_left hle]
      · rw [min_eq_right hge]
        have hpsi_eq : raw.psi h s = raw.psi h m := by
          ext z
          rw [(((h6 hh).2.2 s (hm_pos.le.trans hge)).2.2.2.2.2 z).2.2.2.2.2.2 hge |>.1,
            (((h6 hh).2.2 m hm_pos.le).2.2.2.2.2 z).2.2.2.2.2.2 le_rfl |>.1]
        rw [hpsi_eq]
    have hord : ∀ {x₁ x₂ : ℝ}, a₀ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ m →
        ‖∇ (raw.psi h x₂) y - ∇ (raw.psi h x₁) y‖ ≤ (2 / 3 : ℝ) * raw.q h a₀ y ^ 2 * (x₂ - x₁) := by
      intro x₁ x₂ hx₁ hx12 hx₂
      rcases eq_or_lt_of_le hx₂ with rfl | hx₂m
      · rcases eq_or_lt_of_le hx12 with rfl | hx1m
        · simp
        · have h1 := hgrad_diff_m_le y ⟨ha₀.1.trans_le hx₁, hx1m⟩
          have hqle : raw.q h x₁ y ≤ raw.q h a₀ y := hq_anti ha₀.1 hx₁ y
          have hqnn : 0 ≤ raw.q h x₁ y := by
            unfold Units.q; rw [ite_eq_left ⟨ha₀.1.trans_le hx₁, hx1m⟩]
            exact inv_nonneg.mpr ((h4 hh).2.2.1 x₁ ⟨ha₀.1.trans_le hx₁, hx1m⟩ y).2.2.2.1.le
          have hq2 : raw.q h x₁ y ^ 2 ≤ raw.q h a₀ y ^ 2 := pow_le_pow_left₀ hqnn hqle 2
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq2 (by norm_num)) (sub_nonneg.mpr hx1m.le))
      · have h1 := hgrad_diff_int_le y ⟨ha₀.1.trans_le hx₁, hx12.trans_lt hx₂m⟩
          ⟨ha₀.1.trans_le (hx₁.trans hx12), hx₂m⟩ hx12
        have hqle : raw.q h x₁ y ≤ raw.q h a₀ y := hq_anti ha₀.1 hx₁ y
        have hqnn : 0 ≤ raw.q h x₁ y := by
          unfold Units.q; rw [ite_eq_left ⟨ha₀.1.trans_le hx₁, hx12.trans_lt hx₂m⟩]
          exact inv_nonneg.mpr ((h4 hh).2.2.1 x₁ ⟨ha₀.1.trans_le hx₁, hx12.trans_lt hx₂m⟩ y).2.2.2.1.le
        have hq2 : raw.q h x₁ y ^ 2 ≤ raw.q h a₀ y ^ 2 := pow_le_pow_left₀ hqnn hqle 2
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq2 (by norm_num)) (sub_nonneg.mpr hx12))
    rw [hclamp s₁ hs₁, hclamp s₂ hs₂]
    have hmin_diff : |min s₂ m - min s₁ m| ≤ |s₂ - s₁| := by
      rcases le_total s₁ m with h1 | h1 <;> rcases le_total s₂ m with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right h1, min_eq_left h2, abs_sub_comm (s₂) m, abs_sub_comm s₂ s₁,
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
    have hle_m1 : a₀ ≤ min s₁ m := le_min hs₁ ha₀.2.le
    have hle_m2 : a₀ ≤ min s₂ m := le_min hs₂ ha₀.2.le
    rcases le_total (min s₁ m) (min s₂ m) with h12 | h21
    · calc
        ‖∇ (raw.psi h (min s₂ m)) y - ∇ (raw.psi h (min s₁ m)) y‖
          ≤ (2 / 3 : ℝ) * raw.q h a₀ y ^ 2 * (min s₂ m - min s₁ m) :=
            hord hle_m1 h12 (min_le_right _ _)
        _ = (2 / 3 : ℝ) * raw.q h a₀ y ^ 2 * |min s₂ m - min s₁ m| := by
            rw [abs_of_nonneg (sub_nonneg.mpr h12)]
        _ ≤ (2 / 3 : ℝ) * raw.q h a₀ y ^ 2 * |s₂ - s₁| :=
            mul_le_mul_of_nonneg_left hmin_diff (by positivity)
    · rw [← norm_neg, neg_sub]
      calc
        ‖∇ (raw.psi h (min s₁ m)) y - ∇ (raw.psi h (min s₂ m)) y‖
          ≤ (2 / 3 : ℝ) * raw.q h a₀ y ^ 2 * (min s₁ m - min s₂ m) :=
            hord hle_m2 h21 (min_le_right _ _)
        _ = (2 / 3 : ℝ) * raw.q h a₀ y ^ 2 * |min s₂ m - min s₁ m| := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
        _ ≤ (2 / 3 : ℝ) * raw.q h a₀ y ^ 2 * |s₂ - s₁| :=
            mul_le_mul_of_nonneg_left hmin_diff (by positivity)
  have hpt_grad_deriv : ∀ y : R3, ∀ u : ℝ, 0 < u →
      HasDerivAt (fun s => ∇ (raw.psi h s) y) ((2 / 3 : ℝ) • ∇ (raw.q h u) y) u := by
    intro y u hu
    rcases lt_trichotomy u m with hlt | rfl | hgt
    · have h3sm : Continuous (sphereMoment h y) :=
        ((h3 hh).2.1.continuous.comp ((continuous_const (y := y)).prodMk continuous_id)).congr fun s => by simp only [Function.comp_apply, id_eq]
      have hF_hd : ∀ r, HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, sphereMoment h y τ)
          (sphereMoment h y r) r := fun r =>
        intervalIntegral.integral_hasDerivAt_right (h3sm.intervalIntegrable 0 r)
          h3sm.stronglyMeasurable.stronglyMeasurableAtFilter h3sm.continuousAt
      have hr_hd := ((h4 hh).2.2.1 u ⟨hu, hlt⟩ y).2.2.2.2.2.2.1
      have hcomp := ((hF_hd (raw.r h u y)).scomp u hr_hd).const_smul (2 : ℝ)
      rw [← hgrad_q_formula u ⟨hu, hlt⟩ y] at hcomp
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu hlt] with s hs
      have h6s := (((h6 hh).2.2 s hs.1.le).2.2.2.2.2 y).2.2.2.2.2.1 hs
      dsimp only [Pi.smul_apply, Function.comp_apply]
      rw [h6s.2.2, intervalIntegral.integral_of_le ((h4 hh).2.2.1 s hs y).2.2.2.1.le,
        integral_Ioc_eq_integral_Ioo]
    · have hq0 : raw.q h m = 0 := funext fun z => ((h4 hh).2.2.2.2.2.1 m le_rfl z).1
      have hgrad0 : ∇ (raw.q h m) y = 0 := by
        rw [hq0]; exact gradient_zero y
      rw [hgrad0, smul_zero]
      have hR : HasDerivWithinAt (fun s => ∇ (raw.psi h s) y) 0 (Ici m) m := by
        refine (hasDerivAt_const m (∇ (raw.psi h m) y)).hasDerivWithinAt.congr ?_ rfl
        intro s hs
        have hpsi_eq : raw.psi h s = raw.psi h m := by
          ext z
          rw [(((h6 hh).2.2 s (hm_pos.le.trans hs)).2.2.2.2.2 z).2.2.2.2.2.2 hs |>.1,
            (((h6 hh).2.2 m hm_pos.le).2.2.2.2.2 z).2.2.2.2.2.2 le_rfl |>.1]
        rw [hpsi_eq]
      have hL : HasDerivWithinAt (fun s => ∇ (raw.psi h s) y) 0 (Iic m) m := by
        rw [hasDerivWithinAt_iff_tendsto_slope]
        have hIio : 𝓝[Iic m \ {m}] m = 𝓝[<] m := by
          congr 1; ext s; simp [lt_iff_le_and_ne]
        rw [hIio]
        have hlim_q2 : Tendsto (fun s => (2 / 3 : ℝ) * raw.q h s y ^ 2) (𝓝[<] m) (𝓝 0) := by
          have h1 := ((tendsto_inv_atTop_zero.comp ((h4 hh).1 y).2.2.2).pow 2).const_mul (2 / 3 : ℝ)
          simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h1
          refine h1.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hm_pos), self_mem_nhdsWithin] with s hs0 hsm
          dsimp only [Function.comp_apply]
          unfold Units.q; rw [ite_eq_left ⟨hs0, hsm⟩]
        refine squeeze_zero_norm' ?_ hlim_q2
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hm_pos), self_mem_nhdsWithin] with s hs0 hsm
        have hms : 0 < m - s := sub_pos.mpr hsm
        have hmvt := hgrad_diff_m_le y ⟨hs0, hsm⟩
        rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv,
          show |s - m| = m - s by rw [abs_sub_comm, abs_of_pos hms],
          ← norm_neg (∇ (raw.psi h s) y - ∇ (raw.psi h m) y), neg_sub]
        calc (m - s)⁻¹ * ‖∇ (raw.psi h m) y - ∇ (raw.psi h s) y‖
            ≤ (m - s)⁻¹ * (((2 / 3 : ℝ) * raw.q h s y ^ 2) * (m - s)) :=
              mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hms.le)
          _ = (2 / 3 : ℝ) * raw.q h s y ^ 2 := by field_simp [hms.ne']
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := m)]
      exact hL.union hR
    · have hq0 : raw.q h u = 0 := funext fun z => ((h4 hh).2.2.2.2.2.1 u hgt.le z).1
      have hgrad0 : ∇ (raw.q h u) y = 0 := by
        rw [hq0]; exact gradient_zero y
      rw [hgrad0, smul_zero]
      refine (hasDerivAt_const u (∇ (raw.psi h m) y)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      have hpsi_eq : raw.psi h s = raw.psi h m := by
        ext z
        rw [(((h6 hh).2.2 s (hm_pos.le.trans (le_of_lt hs))).2.2.2.2.2 z).2.2.2.2.2.2 (le_of_lt hs) |>.1,
          (((h6 hh).2.2 m hm_pos.le).2.2.2.2.2 z).2.2.2.2.2.2 le_rfl |>.1]
      rw [hpsi_eq]
  -- Part 6: Strong L² derivative of z and ContDiffOn ℝ 1 z (Ioi 0)
  have hz_hasDeriv : ∀ u : ℝ, 0 < u → HasDerivAt z ((2 / 3 : ℝ) • raw.field (∇ (raw.q h u))) u := by
    intro u hu
    rw [hasDerivAt_iff_tendsto_slope]
    set a₀ := min (u / 2) (m / 2)
    have ha₀_pos : 0 < a₀ := lt_min (half_pos hu) (half_pos hm_pos)
    have ha₀_lt_m : a₀ < m := (min_le_right _ _).trans_lt (half_lt_self hm_pos)
    have ha₀_lt_u : a₀ < u := (min_le_left _ _).trans_lt (half_lt_self hu)
    have ha₀_mem : a₀ ∈ Ioo 0 m := ⟨ha₀_pos, ha₀_lt_m⟩
    have hq4_a₀ : Integrable (fun y => raw.q h a₀ y ^ 4) ν := (hq_facts a₀ ha₀_pos).2.1
    obtain ⟨R, hR1, hRA⟩ := exists_R a₀ ha₀_pos
    have hq_dec_u := hq_unif a₀ ha₀_mem R hR1 hRA u ha₀_lt_u.le
    have hnorm_sq_lim : Tendsto (fun v => ‖slope z u v - (2 / 3 : ℝ) • raw.field (∇ (raw.q h u))‖ ^ 2)
        (𝓝[≠] u) (𝓝 0) := by
      have heq_int : ∀ᶠ v in 𝓝[≠] u,
          ‖slope z u v - (2 / 3 : ℝ) • raw.field (∇ (raw.q h u))‖ ^ 2 =
            ∫ y, ‖(v - u)⁻¹ • (∇ (raw.psi h v) y - ∇ (raw.psi h u) y) -
              (2 / 3 : ℝ) • ∇ (raw.q h u) y‖ ^ 2 ∂ν := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha₀_lt_u)] with v hv
        have hv0 : 0 ≤ v := (ha₀_pos.trans hv).le
        have hrep_sl : Represents raw (slope z u v - (2 / 3 : ℝ) • raw.field (∇ (raw.q h u)))
            (fun y => (v - u)⁻¹ • (∇ (raw.psi h v) y - ∇ (raw.psi h u) y) -
              (2 / 3 : ℝ) • ∇ (raw.q h u) y) := by
          rw [slope_def_module]
          exact represents_sub (represents_smul (v - u)⁻¹ (represents_sub (hrep_z v hv0) (hrep_z u hu.le)))
            (represents_smul (2 / 3 : ℝ) (hq_facts u hu).1)
        exact represents_norm_sq_eq hrep_sl
      refine Tendsto.congr' (heq_int.mono fun v hv => hv.symm) ?_
      rw [show (0 : ℝ) = ∫ _ : R3, (0 : ℝ) ∂ν by simp]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y => (16 / 9 : ℝ) * raw.q h a₀ y ^ 4) ?_ ?_ (hq4_a₀.const_mul (16 / 9 : ℝ)) ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha₀_lt_u)] with v hv
        have hv0 : 0 ≤ v := (ha₀_pos.trans hv).le
        have hrep_sl : Represents raw (slope z u v - (2 / 3 : ℝ) • raw.field (∇ (raw.q h u)))
            (fun y => (v - u)⁻¹ • (∇ (raw.psi h v) y - ∇ (raw.psi h u) y) -
              (2 / 3 : ℝ) • ∇ (raw.q h u) y) := by
          rw [slope_def_module]
          exact represents_sub (represents_smul (v - u)⁻¹ (represents_sub (hrep_z v hv0) (hrep_z u hu.le)))
            (represents_smul (2 / 3 : ℝ) (hq_facts u hu).1)
        exact hrep_sl.1.aestronglyMeasurable.norm.pow 2
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha₀_lt_u), self_mem_nhdsWithin] with v hv hne
        refine ae_of_all _ fun y => ?_
        have hne' : v - u ≠ 0 := sub_ne_zero.mpr hne
        have h1 : ‖(v - u)⁻¹ • (∇ (raw.psi h v) y - ∇ (raw.psi h u) y)‖ ≤ (2 / 3 : ℝ) * raw.q h a₀ y ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          have hlip := hgrad_lip y ha₀_mem ha₀_lt_u.le (le_of_lt hv)
          calc |v - u|⁻¹ * ‖∇ (raw.psi h v) y - ∇ (raw.psi h u) y‖
              ≤ |v - u|⁻¹ * ((2 / 3 : ℝ) * raw.q h a₀ y ^ 2 * |v - u|) :=
                mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg _))
            _ = (2 / 3 : ℝ) * raw.q h a₀ y ^ 2 := by field_simp [abs_ne_zero.mpr hne']
        have h2 : ‖(2 / 3 : ℝ) • ∇ (raw.q h u) y‖ ≤ (2 / 3 : ℝ) * raw.q h a₀ y ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
          have hqu_le : raw.q h u y ≤ raw.q h a₀ y := hq_anti ha₀_pos ha₀_lt_u.le y
          have hqu_nn : 0 ≤ raw.q h u y := by
            unfold Units.q; split_ifs with hmem
            · exact inv_nonneg.mpr ((h4 hh).2.2.1 u hmem y).2.2.2.1.le
            · exact le_rfl
          have hgrad_le : ‖∇ (raw.q h u) y‖ ≤ raw.q h a₀ y ^ 2 :=
            (hq_dec_u y).2.trans (pow_le_pow_left₀ hqu_nn hqu_le 2)
          exact mul_le_mul_of_nonneg_left hgrad_le (by norm_num)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hsub_le : ‖(v - u)⁻¹ • (∇ (raw.psi h v) y - ∇ (raw.psi h u) y) -
            (2 / 3 : ℝ) • ∇ (raw.q h u) y‖ ≤ (4 / 3 : ℝ) * raw.q h a₀ y ^ 2 :=
          (norm_sub_le _ _).trans (by linarith)
        calc
          _ ≤ ((4 / 3 : ℝ) * raw.q h a₀ y ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsub_le 2
          _ = (16 / 9 : ℝ) * raw.q h a₀ y ^ 4 := by ring
      · refine ae_of_all _ fun y => ?_
        have hd := (hasDerivAt_iff_tendsto_slope.mp (hpt_grad_deriv y u hu))
        have hsq := (hd.sub (tendsto_const_nhds (x := (2 / 3 : ℝ) • ∇ (raw.q h u) y))).norm.pow 2
        simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hsq
        simpa [slope_def_module] using hsq
    have hnorm_lim : Tendsto (fun v => ‖slope z u v - (2 / 3 : ℝ) • raw.field (∇ (raw.q h u))‖)
        (𝓝[≠] u) (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq_lim)
      simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
      exact hsqrt
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim
  -- Continuity of u ↦ (2/3) • raw.field (∇ (raw.q h u)) on Ioi 0
  have hgrad_q_cont_pt : ∀ y : R3, ContinuousOn (fun s => ∇ (raw.q h s) y) (Ioi 0) := by
    intro y u hu
    apply ContinuousAt.continuousWithinAt
    rcases lt_trichotomy u m with hlt | rfl | hgt
    · have hr_cont : ContinuousAt (fun s => raw.r h s y) u :=
        ContinuousAt.comp (f := fun s : ℝ => (s, y))
          ((h4 hh).2.1.continuousOn.continuousAt
            ((isOpen_Ioo.preimage continuous_fst).mem_nhds
              (show (u, y) ∈ {p : ℝ × R3 | p.1 ∈ Ioo 0 m} from ⟨hu, hlt⟩)))
          (continuousAt_id.prodMk (continuousAt_const (y := y)))
      have hr0 : 0 < raw.r h u y := ((h4 hh).2.2.1 u ⟨hu, hlt⟩ y).2.2.2.1
      have hP0 : 0 < raw.P h y (raw.r h u y) := ((h4 hh).2.2.1 u ⟨hu, hlt⟩ y).2.2.2.2.2.1
      have hP_cont : ContinuousAt (fun r => raw.P h y r) (raw.r h u y) := by
        have hc : Continuous (fun r => 3 * r ^ 2 * sphereMean h y r) :=
          ((continuous_pow 2).const_mul (3 : ℝ)).mul
            (((h3 hh).1.continuous.comp ((continuous_const (y := y)).prodMk continuous_id)).congr fun s => by simp only [Function.comp_apply, id_eq])
        refine hc.continuousAt.congr ?_
        filter_upwards [Ioi_mem_nhds hr0] with r hr
        exact ((h3 hh).2.2.2.2.2.1 y r hr).2.2.1.symm
      have hsm_cont : ContinuousAt (sphereMoment h y) (raw.r h u y) :=
        (((h3 hh).2.1.continuous.comp ((continuous_const (y := y)).prodMk continuous_id)).congr fun s => by simp only [Function.comp_apply, id_eq]).continuousAt
      have hc_form : ContinuousAt (fun s => (3 * (raw.P h y (raw.r h s y))⁻¹) •
          sphereMoment h y (raw.r h s y)) u :=
        (continuousAt_const.mul ((hP_cont.comp (f := fun s => raw.r h s y) hr_cont).inv₀ hP0.ne')).smul
          (hsm_cont.comp (f := fun s => raw.r h s y) hr_cont)
      refine hc_form.congr ?_
      filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < u from hu) hlt] with s hs
      have hf := hgrad_q_formula s hs y
      have h1 := congrArg (fun v : R3 => (3 / 2 : ℝ) • v) hf
      simp only [smul_smul] at h1
      rw [show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, one_smul,
        show (3 / 2 : ℝ) * (2 * (raw.P h y (raw.r h s y))⁻¹) =
          3 * (raw.P h y (raw.r h s y))⁻¹ by ring] at h1
      exact h1.symm
    · have hq0 : raw.q h m = 0 := funext fun z => ((h4 hh).2.2.2.2.2.1 m le_rfl z).1
      have hgrad0 : ∇ (raw.q h m) y = 0 := by
        rw [hq0]; exact gradient_zero y
      rw [ContinuousAt, hgrad0]
      obtain ⟨R, hR1, hRA⟩ := exists_R (m / 2) (half_pos hm_pos)
      have hlim_q2 : Tendsto (fun s => raw.q h s y ^ 2) (𝓝 m) (𝓝 0) := by
        have hsup : 𝓝[<] m ⊔ 𝓝[≥] m = 𝓝 m := by
          rw [← nhdsWithin_union, Iio_union_Ici, nhdsWithin_univ]
        rw [← hsup]
        refine Tendsto.sup ?_ ?_
        · have h1 := (tendsto_inv_atTop_zero.comp ((h4 hh).1 y).2.2.2).pow 2
          simp only [zero_pow (by norm_num : 2 ≠ 0)] at h1
          refine h1.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hm_pos), self_mem_nhdsWithin] with s hs0 hsm
          dsimp only [Function.comp_apply]
          unfold Units.q; rw [ite_eq_left ⟨hs0, hsm⟩]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          rw [((h4 hh).2.2.2.2.2.1 s hs y).1]; simp
      refine squeeze_zero_norm' ?_ hlim_q2
      filter_upwards [Ioi_mem_nhds (half_lt_self hm_pos)] with s hs
      exact (hq_unif (m / 2) ⟨half_pos hm_pos, half_lt_self hm_pos⟩ R hR1 hRA s
        (le_of_lt hs) y).2
    · refine (continuousAt_const (y := (0 : R3))).congr ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      have hqs0 : raw.q h s = 0 := funext fun z => ((h4 hh).2.2.2.2.2.1 s (le_of_lt hs) z).1
      rw [hqs0]; exact (gradient_zero y).symm
  have hz'_cont : ContinuousOn (fun u => (2 / 3 : ℝ) • raw.field (∇ (raw.q h u))) (Ioi 0) := by
    intro u hu
    apply ContinuousAt.continuousWithinAt
    set a₀ := min (u / 2) (m / 2)
    have ha₀_pos : 0 < a₀ := lt_min (half_pos hu) (half_pos hm_pos)
    have ha₀_lt_m : a₀ < m := (min_le_right _ _).trans_lt (half_lt_self hm_pos)
    have ha₀_lt_u : a₀ < u := (min_le_left _ _).trans_lt (half_lt_self hu)
    have hq4_a₀ : Integrable (fun y => raw.q h a₀ y ^ 4) ν := (hq_facts a₀ ha₀_pos).2.1
    obtain ⟨R, hR1, hRA⟩ := exists_R a₀ ha₀_pos
    have hsq_lim : Tendsto (fun v => ‖raw.field (∇ (raw.q h v)) - raw.field (∇ (raw.q h u))‖ ^ 2)
        (𝓝 u) (𝓝 0) := by
      have heq : ∀ᶠ v in 𝓝 u, ‖raw.field (∇ (raw.q h v)) - raw.field (∇ (raw.q h u))‖ ^ 2 =
          ∫ y, ‖∇ (raw.q h v) y - ∇ (raw.q h u) y‖ ^ 2 ∂ν := by
        filter_upwards [Ioi_mem_nhds ha₀_lt_u] with v hv
        exact represents_norm_sq_eq (represents_sub (hq_facts v (ha₀_pos.trans hv)).1 (hq_facts u hu).1)
      refine Tendsto.congr' (heq.mono fun v hv => hv.symm) ?_
      rw [show (0 : ℝ) = ∫ _ : R3, (0 : ℝ) ∂ν by simp]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y => 4 * raw.q h a₀ y ^ 4) ?_ ?_ (hq4_a₀.const_mul 4) ?_
      · filter_upwards [Ioi_mem_nhds ha₀_lt_u] with v hv
        exact (represents_sub (hq_facts v (ha₀_pos.trans hv)).1 (hq_facts u hu).1).1.aestronglyMeasurable.norm.pow 2
      · filter_upwards [Ioi_mem_nhds ha₀_lt_u] with v hv
        refine ae_of_all _ fun y => ?_
        have hdec_v := (hq_unif a₀ ⟨ha₀_pos, ha₀_lt_m⟩ R hR1 hRA v (le_of_lt hv) y).2
        have hdec_u := (hq_unif a₀ ⟨ha₀_pos, ha₀_lt_m⟩ R hR1 hRA u ha₀_lt_u.le y).2
        have hqv_nn : 0 ≤ raw.q h v y := by
          unfold Units.q; split_ifs with hm; exact inv_nonneg.mpr ((h4 hh).2.2.1 v hm y).2.2.2.1.le; exact le_rfl
        have hqu_nn : 0 ≤ raw.q h u y := by
          unfold Units.q; split_ifs with hm; exact inv_nonneg.mpr ((h4 hh).2.2.1 u hm y).2.2.2.1.le; exact le_rfl
        have hbv : ‖∇ (raw.q h v) y‖ ≤ raw.q h a₀ y ^ 2 :=
          hdec_v.trans (pow_le_pow_left₀ hqv_nn (hq_anti ha₀_pos (le_of_lt hv) y) 2)
        have hbu : ‖∇ (raw.q h u) y‖ ≤ raw.q h a₀ y ^ 2 :=
          hdec_u.trans (pow_le_pow_left₀ hqu_nn (hq_anti ha₀_pos ha₀_lt_u.le y) 2)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc ‖∇ (raw.q h v) y - ∇ (raw.q h u) y‖ ^ 2
            ≤ (2 * raw.q h a₀ y ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
          _ = 4 * raw.q h a₀ y ^ 4 := by ring
      · refine ae_of_all _ fun y => ?_
        have hc := (hgrad_q_cont_pt y).continuousAt (isOpen_Ioi.mem_nhds hu)
        have h := (hc.tendsto.sub (tendsto_const_nhds (x := ∇ (raw.q h u) y))).norm.pow 2
        simpa using h
    have hnorm_lim : Tendsto (fun v => ‖raw.field (∇ (raw.q h v)) - raw.field (∇ (raw.q h u))‖) (𝓝 u) (𝓝 0) := by
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
      simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h
      exact h
    exact (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim).const_smul (2 / 3 : ℝ)
  have hz_cd1 : ContDiffOn ℝ 1 z (Ioi 0) :=
    contDiffOn_succ_of_hasDerivAt_open isOpen_Ioi hz_hasDeriv (contDiffOn_zero.mpr hz'_cont)
  have hz_cont_Ici : ContinuousOn z (Ici 0) := by
    intro u hu
    rcases eq_or_lt_of_le (show 0 ≤ u from hu) with rfl | hpos
    · rw [ContinuousWithinAt, hz0]
      have hsq : Tendsto (fun v => ‖z v‖ ^ 2) (𝓝[≥] 0) (𝓝 0) := by
        have hlim : Tendsto (fun v => 2 * m * C ^ (1 / 3 : ℝ) * v ^ (2 / 3 : ℝ)) (𝓝[≥] 0) (𝓝 0) := by
          have h := (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt
            (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))).const_mul (2 * m * C ^ (1 / 3 : ℝ))
          simpa [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using h
        refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hlim
        filter_upwards [self_mem_nhdsWithin] with v hv using hz_bound1 v hv
      have hnorm : Tendsto (fun v => ‖z v‖) (𝓝[≥] 0) (𝓝 0) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
        simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h
        exact h
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    · exact (hz_cd1.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hpos)).continuousWithinAt
  -- Part 7: Derivative and C¹ regularity of b₁
  have hpsi_pt_deriv : ∀ y : R3, ∀ u : ℝ, 0 < u →
      HasDerivAt (fun s => raw.psi h s y) ((2 / 3 : ℝ) * raw.q h u y) u := by
    intro y u hu
    rcases lt_trichotomy u m with hlt | rfl | hgt
    · exact ((((h6 hh).2.2 u hu.le).2.2.2.2.2 y).2.2.2.2.2.1 ⟨hu, hlt⟩).1
    · rw [((h4 hh).2.2.2.2.2.1 m le_rfl y).1, mul_zero]
      have hR : HasDerivWithinAt (fun s => raw.psi h s y) 0 (Ici m) m :=
        (hasDerivAt_const m (raw.psi h m y)).hasDerivWithinAt.congr
          (fun s hs => by
            rw [((((h6 hh).2.2 s (hm_pos.le.trans hs)).2.2.2.2.2 y).2.2.2.2.2.2 hs).1,
              ((((h6 hh).2.2 m hm_pos.le).2.2.2.2.2 y).2.2.2.2.2.2 le_rfl).1]) rfl
      have hL : HasDerivWithinAt (fun s => raw.psi h s y) 0 (Iic m) m := by
        rw [hasDerivWithinAt_iff_tendsto_slope]
        have hIio : 𝓝[Iic m \ {m}] m = 𝓝[<] m := by congr 1; ext s; simp [lt_iff_le_and_ne]
        rw [hIio]
        have hlim_q : Tendsto (fun s => (2 / 3 : ℝ) * raw.q h s y) (𝓝[<] m) (𝓝 0) := by
          have h1 := (tendsto_inv_atTop_zero.comp ((h4 hh).1 y).2.2.2).const_mul (2 / 3 : ℝ)
          simp only [mul_zero] at h1
          refine h1.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hm_pos), self_mem_nhdsWithin] with s hs0 hsm
          dsimp only [Function.comp_apply]
          unfold Units.q; rw [ite_eq_left ⟨hs0, hsm⟩]
        refine squeeze_zero_norm' ?_ hlim_q
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hm_pos), self_mem_nhdsWithin] with s hs0 hsm
        have hms : 0 < m - s := sub_pos.mpr hsm
        have h6m := (((h6 hh).2.2 m hm_pos.le).2.2.2.2.2 y)
        have h6s := (((h6 hh).2.2 s hs0.le).2.2.2.2.2 y)
        have hdiff : raw.psi h m y - raw.psi h s y = (2 / 3 : ℝ) * ∫ τ in Ioo s m, raw.q h τ y := by
          rw [h6m.2.2.2.1, h6s.2.2.2.1, min_self, min_eq_left hsm.le, ← mul_sub]
          congr 1
          have hunion : Ioo (0 : ℝ) m = Ioo 0 s ∪ Ico s m := (Ioo_union_Ico_eq_Ioo hs0 hsm.le).symm
          have hdisj : Disjoint (Ioo (0 : ℝ) s) (Ico s m) :=
            disjoint_iff_inter_eq_empty.mpr (by ext τ; simp only [mem_inter_iff, mem_Ioo, mem_Ico,
              mem_empty_iff_false, iff_false, not_and]; intro h1 h2; linarith [h1.2, h2])
          have him : IntegrableOn (fun τ => raw.q h τ y) (Ioo 0 m) volume := by
            simpa [m, min_self] using h6m.2.2.1
          rw [hunion, setIntegral_union hdisj measurableSet_Ico
            (him.mono_set (Ioo_subset_Ioo_right hsm.le))
            (him.mono_set fun τ hτ => ⟨hs0.trans_le hτ.1, hτ.2⟩),
            add_sub_cancel_left, integral_Ico_eq_integral_Ioo]
        have hnn : 0 ≤ raw.psi h m y - raw.psi h s y := by
          rw [hdiff]
          refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun τ hτ => ?_)
          unfold Units.q; rw [ite_eq_left ⟨hs0.trans hτ.1, hτ.2⟩]
          exact inv_nonneg.mpr ((h4 hh).2.2.1 τ ⟨hs0.trans hτ.1, hτ.2⟩ y).2.2.2.1.le
        have hle : raw.psi h m y - raw.psi h s y ≤ (2 / 3 : ℝ) * raw.q h s y * (m - s) := by
          rw [hdiff]
          have him : IntegrableOn (fun τ => raw.q h τ y) (Ioo s m) volume :=
            (by simpa [m, min_self] using h6m.2.2.1 : IntegrableOn (fun τ => raw.q h τ y) (Ioo 0 m) volume).mono_set
              (Ioo_subset_Ioo_left hs0.le)
          have h1 := setIntegral_mono_on him (integrableOn_const (by simp)) measurableSet_Ioo
            fun τ hτ => hq_anti hs0 hτ.1.le y
          have hsm_le : s ≤ m := le_of_lt hsm
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hsm_le, smul_eq_mul] at h1
          linarith
        rw [slope_def_field, Real.norm_eq_abs, abs_div,
          show |raw.psi h s y - raw.psi h m y| = raw.psi h m y - raw.psi h s y by
            rw [abs_sub_comm, abs_of_nonneg hnn],
          show |s - m| = m - s by rw [abs_sub_comm, abs_of_pos hms]]
        rw [div_le_iff₀ hms]; exact hle
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := m)]
      exact hL.union hR
    · rw [((h4 hh).2.2.2.2.2.1 u hgt.le y).1, mul_zero]
      refine (hasDerivAt_const u (raw.psi h m y)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      rw [((((h6 hh).2.2 s (hm_pos.le.trans (le_of_lt hs))).2.2.2.2.2 y).2.2.2.2.2.2 (le_of_lt hs)).1,
        ((((h6 hh).2.2 m hm_pos.le).2.2.2.2.2 y).2.2.2.2.2.2 le_rfl).1]
  have hhpsi_hasDeriv : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun s => ∫ y, h y * raw.psi h s y ∂ν) ((2 / 3 : ℝ) * ∫ y, h y * raw.q h u y ∂ν) u := by
    intro u hu
    set a₀ := u / 2
    have ha₀ : 0 < a₀ := half_pos hu
    have hq_cap : ∀ s, a₀ < s → ∀ y, raw.q h s y ≤ (C / a₀) ^ (1 / 3 : ℝ) := by
      intro s hs y
      by_cases hsm : s < m
      · have hlb := ((h4 hh).2.2.1 s ⟨ha₀.trans hs, hsm⟩ y).2.2.2.2.2.2.2.2.1
        have hsC : 0 < (s / C) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (div_pos (ha₀.trans hs) hh.cap_pos) _
        unfold Units.q; rw [ite_eq_left ⟨ha₀.trans hs, hsm⟩]
        calc (raw.r h s y)⁻¹ ≤ ((s / C) ^ (1 / 3 : ℝ))⁻¹ := inv_anti₀ hsC hlb
          _ = (C / s) ^ (1 / 3 : ℝ) := by
              rw [← Real.inv_rpow (div_pos (ha₀.trans hs) hh.cap_pos).le, inv_div]
          _ ≤ (C / a₀) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (div_pos hh.cap_pos (ha₀.trans hs)).le
                (div_le_div_of_nonneg_left hh.cap_pos.le ha₀ hs.le) (by norm_num)
      · rw [((h4 hh).2.2.2.2.2.1 s (le_of_not_gt hsm) y).1]
        exact Real.rpow_nonneg (div_pos hh.cap_pos ha₀).le _
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
      (F := fun s y => h y * raw.psi h s y)
      (F' := fun s y => h y * ((2 / 3 : ℝ) * raw.q h s y))
      (bound := fun y => (2 / 3 : ℝ) * (C / a₀) ^ (1 / 3 : ℝ) * h y)
      (Ioi_mem_nhds (half_lt_self hu))
      (by
        filter_upwards [Ioi_mem_nhds (half_lt_self hu)] with s hs
        exact (hhpsi_int s (ha₀.trans hs).le).aestronglyMeasurable)
      (hhpsi_int u hu.le)
      (by
        have hq_meas : Measurable (raw.q h u) :=
          (h4 hh).2.2.2.2.2.2.1.comp ((measurable_const : Measurable fun _ : R3 => u).prodMk measurable_id)
        exact (hh.smooth.continuous.measurable.mul (hq_meas.const_mul (2 / 3 : ℝ))).aestronglyMeasurable)
      (ae_of_all _ fun y s hs => by
        have hqnn : 0 ≤ raw.q h s y := by
          unfold Units.q; split_ifs with hm
          · exact inv_nonneg.mpr ((h4 hh).2.2.1 s hm y).2.2.2.1.le
          · exact le_rfl
        rw [Real.norm_of_nonneg (mul_nonneg (hh.pos y).le (mul_nonneg (by norm_num) hqnn))]
        have hle := hq_cap s hs y
        calc h y * ((2 / 3 : ℝ) * raw.q h s y)
            ≤ h y * ((2 / 3 : ℝ) * (C / a₀) ^ (1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by norm_num)) (hh.pos y).le
          _ = (2 / 3 : ℝ) * (C / a₀) ^ (1 / 3 : ℝ) * h y := by ring)
      (hh_int.const_mul _)
      (ae_of_all _ fun y s hs => (hpsi_pt_deriv y s (ha₀.trans hs)).const_mul (h y))).2
    refine hres.congr_deriv ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  have hb₁_hasDeriv : ∀ u : ℝ, 0 < u →
      HasDerivAt b₁ ((2 / 3 : ℝ) * ∫ y, raw.q h u y * raw.S h u y ∂ν) u := by
    intro u hu
    have hnorm_hd : HasDerivAt (fun s => (1 / 4 : ℝ) * ‖z s‖ ^ 2)
        ((1 / 3 : ℝ) * inner ℝ (z u) (raw.field (∇ (raw.q h u)))) u := by
      have h1 := ((hz_hasDeriv u hu).norm_sq).const_mul (1 / 4 : ℝ)
      refine h1.congr_deriv ?_
      rw [real_inner_smul_right]; ring
    have hdiff := (hhpsi_hasDeriv u hu).sub hnorm_hd
    refine hdiff.congr_deriv ?_
    by_cases hum : u < m
    · obtain ⟨R, hR1, hRA⟩ := exists_R u hu
      have hq_cd : ContDiff ℝ 4 (raw.q h u) := (h4 hh).2.2.2.1 u ⟨hu, hum⟩
      have hq_dec := hq_unif u ⟨hu, hum⟩ R hR1 hRA u le_rfl
      set Q := qBound C u R
      have hQ_nn : 0 ≤ Q := le_trans (by norm_num) (le_max_left _ _)
      have hq_fd : FieldDecay (raw.q h u) Q (Q ^ 2) := by
        intro y
        have hqnn : 0 ≤ raw.q h u y := by
          unfold Units.q; rw [ite_eq_left ⟨hu, hum⟩]
          exact inv_nonneg.mpr ((h4 hh).2.2.1 u ⟨hu, hum⟩ y).2.2.2.1.le
        refine ⟨by rw [abs_of_nonneg hqnn]; exact (hq_dec y).1, ?_⟩
        calc ‖∇ (raw.q h u) y‖ ≤ raw.q h u y ^ 2 := (hq_dec y).2
          _ ≤ (Q / (1 + ‖y‖)) ^ 2 := pow_le_pow_left₀ hqnn (hq_dec y).1 2
          _ = Q ^ 2 / (1 + ‖y‖) ^ 2 := div_pow _ _ _
      have hwp := (hweak_U u hu.le).1 (raw.q h u) Q (Q ^ 2) (hq_cd.of_le (by norm_num)) hq_fd
      have hinner : inner ℝ (z u) (raw.field (∇ (raw.q h u))) =
          2 * ∫ y, (h y - raw.S h u y) * raw.q h u y ∂ν := by
        rw [represents_inner_eq (hrep_z u hu.le) (hq_facts u hu).1]
        have h1 : (∫ y, inner ℝ (∇ (raw.psi h u) y) (∇ (raw.q h u) y) ∂ν) =
            (2 / 3 : ℝ) * ∫ y, inner ℝ (∇ (raw.U h u) y) (∇ (raw.q h u) y) ∂ν := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          rw [hgrad_psi_eq u hu.le y, real_inner_smul_left]
        rw [h1, hwp.2.2]
        change (2 / 3 : ℝ) * (3 * ∫ y, (h y - raw.S h u y) * raw.q h u y ∂ν) = _
        ring
      have hhq_int : Integrable (fun y => h y * raw.q h u y) ν := by
        refine (hh_int.const_mul Q).mono'
          (hh.smooth.continuous.mul hq_cd.continuous).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        have hqnn : 0 ≤ raw.q h u y := by
          unfold Units.q; rw [ite_eq_left ⟨hu, hum⟩]
          exact inv_nonneg.mpr ((h4 hh).2.2.1 u ⟨hu, hum⟩ y).2.2.2.1.le
        rw [Real.norm_of_nonneg (mul_nonneg (hh.pos y).le hqnn)]
        have hqle : raw.q h u y ≤ Q := (hq_dec y).1.trans (div_le_self hQ_nn (by linarith [norm_nonneg y]))
        exact (mul_le_mul_of_nonneg_left hqle (hh.pos y).le).trans_eq (mul_comm _ _)
      have hqS_int : Integrable (fun y => raw.S h u y * raw.q h u y) ν :=
        (hq_facts u hu).2.2.congr (ae_of_all _ fun y => mul_comm _ _)
      have hsub_int : (∫ y, (h y - raw.S h u y) * raw.q h u y ∂ν) =
          (∫ y, h y * raw.q h u y ∂ν) - ∫ y, raw.S h u y * raw.q h u y ∂ν := by
        have hrw : (fun y => (h y - raw.S h u y) * raw.q h u y) =
            fun y => h y * raw.q h u y - raw.S h u y * raw.q h u y := by ext y; ring
        rw [hrw, integral_sub hhq_int hqS_int]
      have hcomm : (∫ y, raw.S h u y * raw.q h u y ∂ν) = ∫ y, raw.q h u y * raw.S h u y ∂ν :=
        integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
      rw [hinner, hsub_int, hcomm]; ring
    · have hmu : m ≤ u := le_of_not_gt hum
      have hq0 : raw.q h u = 0 := funext fun y => ((h4 hh).2.2.2.2.2.1 u hmu y).1
      have hS0 : raw.S h u = 0 := funext fun y => ((h4 hh).2.2.2.2.2.1 u hmu y).2
      have hgrad0 : ∇ (raw.q h u) = 0 := by
        rw [hq0]; exact funext gradient_zero
      have hfield0 : raw.field (∇ (raw.q h u)) = 0 := by
        have hsq : ‖raw.field (∇ (raw.q h u))‖ ^ 2 = 0 := by
          rw [represents_norm_sq_eq (hq_facts u hu).1, hgrad0]; simp
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hfield0]
      simp [hq0, hS0]
  have hb₁_cd1 : ContDiffOn ℝ 1 b₁ (Ioi 0) := by
    have hcont_hq : ContinuousOn (fun u => (2 / 3 : ℝ) * ∫ y, h y * raw.q h u y ∂ν) (Ioi 0) := by
      intro u hu
      apply ContinuousAt.continuousWithinAt
      set a₀ := u / 2
      have ha₀ : 0 < a₀ := half_pos hu
      have hq_cap : ∀ s, a₀ < s → ∀ y, raw.q h s y ≤ (C / a₀) ^ (1 / 3 : ℝ) := by
        intro s hs y
        by_cases hsm : s < m
        · have hlb := ((h4 hh).2.2.1 s ⟨ha₀.trans hs, hsm⟩ y).2.2.2.2.2.2.2.2.1
          have hsC : 0 < (s / C) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (div_pos (ha₀.trans hs) hh.cap_pos) _
          unfold Units.q; rw [ite_eq_left ⟨ha₀.trans hs, hsm⟩]
          calc (raw.r h s y)⁻¹ ≤ ((s / C) ^ (1 / 3 : ℝ))⁻¹ := inv_anti₀ hsC hlb
            _ = (C / s) ^ (1 / 3 : ℝ) := by
                rw [← Real.inv_rpow (div_pos (ha₀.trans hs) hh.cap_pos).le, inv_div]
            _ ≤ (C / a₀) ^ (1 / 3 : ℝ) :=
                Real.rpow_le_rpow (div_pos hh.cap_pos (ha₀.trans hs)).le
                  (div_le_div_of_nonneg_left hh.cap_pos.le ha₀ hs.le) (by norm_num)
        · rw [((h4 hh).2.2.2.2.2.1 s (le_of_not_gt hsm) y).1]
          exact Real.rpow_nonneg (div_pos hh.cap_pos ha₀).le _
      refine continuousAt_const.mul (continuousAt_of_dominated
        (bound := fun y => (C / a₀) ^ (1 / 3 : ℝ) * h y) ?_ ?_ (hh_int.const_mul _) ?_)
      · filter_upwards [Ioi_mem_nhds (half_lt_self hu)] with s hs
        have hq_meas : Measurable (raw.q h s) :=
          (h4 hh).2.2.2.2.2.2.1.comp ((measurable_const : Measurable fun _ : R3 => s).prodMk measurable_id)
        exact (hh.smooth.continuous.measurable.mul hq_meas).aestronglyMeasurable
      · filter_upwards [Ioi_mem_nhds (half_lt_self hu)] with s hs
        refine ae_of_all _ fun y => ?_
        have hqnn : 0 ≤ raw.q h s y := by
          unfold Units.q; split_ifs with hm
          · exact inv_nonneg.mpr ((h4 hh).2.2.1 s hm y).2.2.2.1.le
          · exact le_rfl
        rw [Real.norm_of_nonneg (mul_nonneg (hh.pos y).le hqnn)]
        exact (mul_le_mul_of_nonneg_left (hq_cap s hs y) (hh.pos y).le).trans_eq (mul_comm _ _)
      · refine ae_of_all _ fun y => ?_
        have hc : ContinuousAt (fun s => raw.q h s y) u := by
          rcases lt_trichotomy u m with hlt | rfl | hgt
          · have hr_cont : ContinuousAt (fun s => raw.r h s y) u :=
              ContinuousAt.comp (f := fun s : ℝ => (s, y))
                ((h4 hh).2.1.continuousOn.continuousAt
                  ((isOpen_Ioo.preimage continuous_fst).mem_nhds
                    (show (u, y) ∈ {p : ℝ × R3 | p.1 ∈ Ioo 0 m} from ⟨hu, hlt⟩)))
                (continuousAt_id.prodMk (continuousAt_const (y := y)))
            refine (hr_cont.inv₀ ((h4 hh).2.2.1 u ⟨hu, hlt⟩ y).2.2.2.1.ne').congr ?_
            filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < u from hu) hlt] with s hs
            unfold Units.q; rw [ite_eq_left hs]; rfl
          · rw [ContinuousAt, ((h4 hh).2.2.2.2.2.1 m le_rfl y).1]
            have hsup : 𝓝[<] m ⊔ 𝓝[≥] m = 𝓝 m := by
              rw [← nhdsWithin_union, Iio_union_Ici, nhdsWithin_univ]
            rw [← hsup]
            refine Tendsto.sup ?_ ?_
            · refine (tendsto_inv_atTop_zero.comp ((h4 hh).1 y).2.2.2).congr' ?_
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hm_pos), self_mem_nhdsWithin] with s hs0 hsm
              dsimp only [Function.comp_apply]
              unfold Units.q; rw [ite_eq_left ⟨hs0, hsm⟩]
            · refine tendsto_const_nhds.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with s hs
              exact ((h4 hh).2.2.2.2.2.1 s hs y).1.symm
          · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
            filter_upwards [Ioi_mem_nhds hgt] with s hs
            exact ((h4 hh).2.2.2.2.2.1 s (le_of_lt hs) y).1.symm
        exact continuousAt_const.mul hc
    have hcont_inner : ContinuousOn (fun u => (1 / 3 : ℝ) * inner ℝ (z u) (raw.field (∇ (raw.q h u))))
        (Ioi 0) := by
      have hz'_unscaled : ContinuousOn (fun u => raw.field (∇ (raw.q h u))) (Ioi 0) := by
        refine (hz'_cont.const_smul (3 / 2 : ℝ)).congr fun u _ => ?_
        change raw.field (∇ (raw.q h u)) = (3 / 2 : ℝ) • ((2 / 3 : ℝ) • raw.field (∇ (raw.q h u)))
        rw [smul_smul]; norm_num
      exact continuousOn_const.mul (hz_cd1.continuousOn.inner hz'_unscaled)
    have hderiv_eq : ∀ u ∈ Ioi (0 : ℝ),
        HasDerivAt b₁ ((2 / 3 : ℝ) * (∫ y, h y * raw.q h u y ∂ν) -
          (1 / 3 : ℝ) * inner ℝ (z u) (raw.field (∇ (raw.q h u)))) u := by
      intro u hu
      have hnorm_hd : HasDerivAt (fun s => (1 / 4 : ℝ) * ‖z s‖ ^ 2)
          ((1 / 3 : ℝ) * inner ℝ (z u) (raw.field (∇ (raw.q h u)))) u := by
        have h1 := ((hz_hasDeriv u hu).norm_sq).const_mul (1 / 4 : ℝ)
        refine h1.congr_deriv ?_
        rw [real_inner_smul_right]; ring
      exact (hhpsi_hasDeriv u hu).sub hnorm_hd
    exact contDiffOn_succ_of_hasDerivAt_open isOpen_Ioi hderiv_eq (contDiffOn_zero.mpr (hcont_hq.sub hcont_inner))
  have hb₁_cont_Ici : ContinuousOn b₁ (Ici 0) := by
    intro u hu
    rcases eq_or_lt_of_le (show 0 ≤ u from hu) with rfl | hpos
    · rw [ContinuousWithinAt, hb₁0]
      have hlim_rhs : Tendsto (fun v => (3 / 2 : ℝ) * m * C ^ (1 / 3 : ℝ) * v ^ (2 / 3 : ℝ))
          (𝓝[≥] 0) (𝓝 0) := by
        have h := (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))).const_mul ((3 / 2 : ℝ) * m * C ^ (1 / 3 : ℝ))
        simpa [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using h
      refine squeeze_zero_norm' ?_ hlim_rhs
      filter_upwards [self_mem_nhdsWithin] with v hv
      have h1 : 0 ≤ ∫ y, h y * raw.psi h v y ∂ν :=
        integral_nonneg fun y => mul_nonneg (hh.pos y).le
          ((((h6 hh).2.2 v hv).2.2.2.2.2 y).2.2.2.2.1).1
      have h2 : (∫ y, h y * raw.psi h v y ∂ν) ≤ m * (C ^ (1 / 3 : ℝ) * v ^ (2 / 3 : ℝ)) := by
        have hle := integral_mono (hhpsi_int v hv)
          (hh_int.mul_const (C ^ (1 / 3 : ℝ) * v ^ (2 / 3 : ℝ)))
          (fun y => mul_le_mul_of_nonneg_left ((((h6 hh).2.2 v hv).2.2.2.2.2 y).2.2.2.2.1).2 (hh.pos y).le)
        rwa [integral_mul_const] at hle
      have h3 := hz_bound1 v hv
      dsimp [b₁]; unfold Units.B1
      rw [raw_fieldFactor_eq]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg (by positivity)]; linarith)
    · exact (hb₁_cd1.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hpos)).continuousWithinAt
  -- Part 8: b₂ Jensen bound, integrability, positivity, and two derivatives
  have hM_meas : Measurable (fun p : R3 × ℝ => raw.M h p.1 p.2) :=
    ballMass_measurable_prod (hh.smooth.continuous.measurable.const_mul (c ^ 3))
  have hbKernel_meas : ∀ u : ℝ, Measurable (raw.bKernel h u) := fun u => by
    unfold Units.bKernel
    exact ((hM_meas.pow_const 2).sub
      (((hM_meas.sub measurable_const).max measurable_const).pow_const 2)).div
      (measurable_snd.pow_const 5)
  have hb₂_jensen : ∀ u : ℝ, 0 ≤ u →
      Integrable (raw.bKernel h u) raw.cylinder ∧
      (0 < u → 0 < b₂ u ∧ b₂ u ≤ raw.power h * u ^ (2 / 3 : ℝ)) := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · refine ⟨?_, fun h => (lt_irrefl 0 h).elim⟩
      have h0 : raw.bKernel h 0 =ᵐ[raw.cylinder] 0 := by
        filter_upwards [ae_cylinder_pos] with p hp
        have hMnn : 0 ≤ raw.M h p.1 p.2 := (((h3 hh).2.2.2.2.2.2.1 p.2 hp.le).2.2 p.1).1
        unfold Units.bKernel; simp [max_eq_left hMnn]
      exact (integrable_zero _ _ _).congr h0.symm
    · -- Unit-ball measure ν (Metric.ball 0 1) = 1
      let μ₁ : Measure R3 := Measure.restrict ν (Metric.ball (0 : R3) 1)
      have hμ₁_univ : μ₁ univ = 1 := by
        dsimp [μ₁]
        rw [Measure.restrict_apply_univ, raw_space_eq, smul_apply, smul_eq_mul,
          EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
          ← ENNReal.ofReal_mul c_cubed_pos.le,
          show c ^ 3 * (Real.pi * 4 / 3) = 1 by
            have := c_cubed_mul_four_pi; linarith,
          ENNReal.ofReal_one]
      have : IsProbabilityMeasure μ₁ := ⟨hμ₁_univ⟩
      have hμ₁_int : ∀ {f : R3 → ℝ}, Continuous f → Integrable f μ₁ := fun {f} hf => by
        have hvol : IntegrableOn f (Metric.ball (0 : R3) 1) volume :=
          (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
            Metric.ball_subset_closedBall
        dsimp [μ₁]
        rw [raw_space_eq, Measure.restrict_smul]
        exact hvol.smul_measure ENNReal.ofReal_ne_top
      have hM_unit : ∀ (y : R3) {t : ℝ}, 0 < t →
          raw.M h y t = ∫ w, t ^ 3 * h (y + t • w) ∂μ₁ := by
        intro y t ht
        unfold Units.M Units.dxDensity
        rw [OneSided.A.ballMass_unit _ y ht, integral_const_mul]
        dsimp [μ₁]
        rw [raw_space_eq, Measure.restrict_smul, integral_smul_measure,
          ENNReal.toReal_ofReal c_cubed_pos.le,
          smul_eq_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun w _ => by ring
      -- Pointwise Jensen on each (y, t)
      have hpt_jensen : ∀ (y : R3) {t : ℝ}, 0 < t →
          phiU u (raw.M h y t) ≤ ∫ w, phiU u (t ^ 3 * h (y + t • w)) ∂μ₁ := by
        intro y t ht
        have hc_w : Continuous (fun w : R3 => t ^ 3 * h (y + t • w)) :=
          by have := hh.smooth.continuous; fun_prop
        have hi_w : Integrable (fun w : R3 => t ^ 3 * h (y + t • w)) μ₁ := hμ₁_int hc_w
        have hc_phi : Continuous (fun w : R3 => phiU u (t ^ 3 * h (y + t • w))) :=
          (hc_w.pow 2).sub (((hc_w.sub continuous_const).max continuous_const).pow 2)
        have hi_phi : Integrable (fun w : R3 => phiU u (t ^ 3 * h (y + t • w))) μ₁ := hμ₁_int hc_phi
        have hdiff_i : Integrable (fun w : R3 =>
            2 * min (raw.M h y t) u * (t ^ 3 * h (y + t • w) - raw.M h y t)) μ₁ :=
          (hi_w.sub (integrable_const _)).const_mul _
        have hlin_int : Integrable (fun w : R3 => phiU u (raw.M h y t) +
            2 * min (raw.M h y t) u * (t ^ 3 * h (y + t • w) - raw.M h y t)) μ₁ :=
          (integrable_const _).add hdiff_i
        have hmono := integral_mono hlin_int hi_phi fun w => phiU_supporting_line
        rw [integral_add (integrable_const _) hdiff_i,
          integral_const, integral_const_mul, integral_sub hi_w (integrable_const _),
          integral_const] at hmono
        simp only [probReal_univ, one_smul] at hmono
        rw [← hM_unit y ht, sub_self, mul_zero, add_zero] at hmono
        exact hmono
      -- Slice lintegral bound for t > 0
      have hslice_le : ∀ t : ℝ, 0 < t →
          (∫⁻ y : R3, ENNReal.ofReal (raw.bKernel h u (y, t)) ∂ν) ≤
            ∫⁻ y : R3, ENNReal.ofReal (phiU u (t ^ 3 * h y) / t ^ 5) ∂ν := by
        intro t ht
        have hphi_meas : Measurable (fun p : R3 × R3 => ENNReal.ofReal (phiU u (t ^ 3 * h (p.1 + t • p.2)) / t ^ 5)) := by
          have hc_p : Continuous (fun p : R3 × R3 => t ^ 3 * h (p.1 + t • p.2)) :=
            by have := hh.smooth.continuous; fun_prop
          have hc : Continuous (fun p : R3 × R3 => phiU u (t ^ 3 * h (p.1 + t • p.2)) / t ^ 5) :=
            ((hc_p.pow 2).sub (((hc_p.sub continuous_const).max continuous_const).pow 2)).div_const _
          exact ENNReal.measurable_ofReal.comp hc.measurable
        have h1 : (∫⁻ y : R3, ENNReal.ofReal (raw.bKernel h u (y, t)) ∂ν) ≤
            ∫⁻ y : R3, ∫⁻ w : R3, ENNReal.ofReal (phiU u (t ^ 3 * h (y + t • w)) / t ^ 5) ∂μ₁ ∂ν := by
          refine lintegral_mono fun y => ?_
          have hc_w : Continuous (fun w : R3 => t ^ 3 * h (y + t • w)) :=
            by have := hh.smooth.continuous; fun_prop
          have hc_phi : Continuous (fun w : R3 => phiU u (t ^ 3 * h (y + t • w)) / t ^ 5) :=
            ((hc_w.pow 2).sub (((hc_w.sub continuous_const).max continuous_const).pow 2)).div_const _
          have hi_phi : Integrable (fun w : R3 => phiU u (t ^ 3 * h (y + t • w)) / t ^ 5) μ₁ :=
            hμ₁_int hc_phi
          rw [← ofReal_integral_eq_lintegral_ofReal hi_phi
            (ae_of_all _ fun w => div_nonneg (phiU_nonneg hu_pos.le (mul_nonneg (pow_nonneg ht.le 3) (hh.pos _).le))
              (pow_nonneg ht.le 5)), integral_div]
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hpt_jensen y ht) (pow_nonneg ht.le 5))
        refine h1.trans_eq ?_
        rw [lintegral_lintegral_swap hphi_meas.aemeasurable]
        have htrans : ∀ w : R3,
            (∫⁻ y : R3, ENNReal.ofReal (phiU u (t ^ 3 * h (y + t • w)) / t ^ 5) ∂ν) =
              ∫⁻ y : R3, ENNReal.ofReal (phiU u (t ^ 3 * h y) / t ^ 5) ∂ν := by
          intro w
          rw [raw_space_eq, lintegral_smul_measure, lintegral_smul_measure]
          congr 1
          exact lintegral_add_right_eq_self
            (fun z => ENNReal.ofReal (phiU u (t ^ 3 * h z) / t ^ 5)) (t • w)
        simp_rw [htrans]
        simp [hμ₁_univ]
      -- Total lintegral bound on raw.cylinder
      have htot_le : (∫⁻ p, ENNReal.ofReal (raw.bKernel h u p) ∂raw.cylinder) ≤
          ENNReal.ofReal ((9 / 4 : ℝ) * raw.power h * u ^ (2 / 3 : ℝ)) := by
        unfold Units.cylinder
        rw [lintegral_prod_symm _ (hbKernel_meas u).ennreal_ofReal.aemeasurable]
        have h1 : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : R3, ENNReal.ofReal (raw.bKernel h u (y, t)) ∂ν) ≤
            ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : R3, ENNReal.ofReal (phiU u (t ^ 3 * h y) / t ^ 5) ∂ν :=
          setLIntegral_mono' measurableSet_Ioi fun t ht => hslice_le t ht
        refine h1.trans_eq ?_
        have hmeas_F : Measurable (fun p : ℝ × R3 => ENNReal.ofReal (phiU u (p.1 ^ 3 * h p.2) / p.1 ^ 5)) := by
          have hm : Measurable (fun p : ℝ × R3 => phiU u (p.1 ^ 3 * h p.2) / p.1 ^ 5) := by
            unfold phiU
            exact (((measurable_fst.pow_const 3).mul (hh.smooth.continuous.measurable.comp measurable_snd)).pow_const 2 |>.sub
              ((((measurable_fst.pow_const 3).mul (hh.smooth.continuous.measurable.comp measurable_snd)).sub measurable_const).max
                measurable_const |>.pow_const 2)).div (measurable_fst.pow_const 5)
          exact ENNReal.measurable_ofReal.comp hm
        rw [lintegral_lintegral_swap hmeas_F.aemeasurable]
        have hinner : ∀ y : R3,
            (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (phiU u (t ^ 3 * h y) / t ^ 5)) =
              ENNReal.ofReal ((9 / 4 : ℝ) * h y ^ (4 / 3 : ℝ) * u ^ (2 / 3 : ℝ)) := by
          intro y
          obtain ⟨hi, hval⟩ := integral_phiU_radial (hh.pos y) hu_pos
          rw [← ofReal_integral_eq_lintegral_ofReal hi
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
              div_nonneg (phiU_nonneg hu_pos.le (mul_nonneg (pow_nonneg (le_of_lt ht) 3) (hh.pos y).le))
                (pow_nonneg (le_of_lt ht) 5)), hval]
        simp_rw [hinner]
        have hi_rhs : Integrable (fun y => (9 / 4 : ℝ) * h y ^ (4 / 3 : ℝ) * u ^ (2 / 3 : ℝ)) ν :=
          (hpow_int.const_mul (9 / 4 : ℝ)).mul_const (u ^ (2 / 3 : ℝ))
        rw [← ofReal_integral_eq_lintegral_ofReal hi_rhs
          (ae_of_all _ fun y => by have := hh.pos y; positivity),
          integral_mul_const, integral_const_mul]
        rfl
      have hker_nn : ∀ᵐ p : R3 × ℝ ∂raw.cylinder, 0 ≤ raw.bKernel h u p := by
        filter_upwards [ae_cylinder_pos] with p hp
        have hMnn : 0 ≤ raw.M h p.1 p.2 := (((h3 hh).2.2.2.2.2.2.1 p.2 hp.le).2.2 p.1).1
        exact div_nonneg (phiU_nonneg hu_pos.le hMnn) (pow_nonneg hp.le 5)
      have hbK_int : Integrable (raw.bKernel h u) raw.cylinder := by
        refine ⟨(hbKernel_meas u).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal hker_nn]
        exact htot_le.trans_lt ENNReal.ofReal_lt_top
      refine ⟨hbK_int, fun _ => ⟨?_, ?_⟩⟩
      · -- 0 < b₂ u
        dsimp [b₂]; unfold Units.B
        rw [ite_eq_left hu_pos, raw_fieldFactor_eq, mul_one]
        apply mul_pos (by norm_num)
        rw [integral_pos_iff_support_of_nonneg_ae hker_nn hbK_int]
        have hsub : (Metric.ball (0 : R3) 1 ×ˢ Ioo (1 : ℝ) 2) ⊆
            Function.support (raw.bKernel h u) := by
          intro p hp
          have hp2 : 0 < p.2 := by linarith [hp.2.1]
          have hMpos : 0 < raw.M h p.1 p.2 := (((h4 hh).1 p.1).2.1.mapsTo hp2).1
          have hval : 0 < raw.bKernel h u p := div_pos (phiU_pos hu_pos hMpos) (pow_pos hp2 5)
          exact hval.ne'
        refine lt_of_lt_of_le ?_ (measure_mono hsub)
        unfold Units.cylinder
        rw [Measure.prod_prod, raw_space_eq, smul_apply, smul_eq_mul,
          Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr (show Ioo (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) from fun t ht => zero_lt_one.trans ht.1)]
        have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal (c ^ 3) * volume (Metric.ball (0 : R3) 1) :=
          ENNReal.mul_pos ofReal_c_cubed_ne_zero (Metric.measure_ball_pos volume (0 : R3) zero_lt_one).ne'
        have h2 : (0 : ℝ≥0∞) < volume (Ioo (1 : ℝ) 2) := by
          rw [Real.volume_Ioo]; norm_num
        exact ENNReal.mul_pos h1.ne' h2.ne'
      · -- b₂ u ≤ raw.power h * u ^ (2 / 3)
        dsimp [b₂]; unfold Units.B
        rw [ite_eq_left hu_pos, raw_fieldFactor_eq, mul_one]
        have hle_real : (∫ p, raw.bKernel h u p ∂raw.cylinder) ≤
            (9 / 4 : ℝ) * raw.power h * u ^ (2 / 3 : ℝ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hbK_int hker_nn] at htot_le
          exact (ENNReal.ofReal_le_ofReal_iff (by have := positiveDensity_power_pos hh; positivity)).mp htot_le
        linarith
  have hb₂0 : b₂ 0 = 0 := by dsimp [b₂]; unfold Units.B; simp
  -- First derivative of b₂
  have hb₂_hasDeriv : ∀ u : ℝ, 0 < u →
      Integrable (superMass h u) raw.cylinder ∧
      HasDerivAt b₂ ((8 / 9 : ℝ) * ∫ p, superMass h u p ∂raw.cylinder) u := by
    intro u hu
    set a₀ := u / 2
    have ha₀ : 0 < a₀ := half_pos hu
    set tmin : ℝ := (a₀ / C) ^ (1 / 3 : ℝ)
    have htmin : 0 < tmin := Real.rpow_pos_of_pos (div_pos ha₀ hh.cap_pos) _
    have htmin3 : tmin ^ 3 = a₀ / C := by
      dsimp [tmin]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos ha₀ hh.cap_pos).le]; norm_num
    let bound : R3 × ℝ → ℝ := fun p => (Ici tmin).indicator (fun t => 2 * raw.M h p.1 t / t ^ 5) p.2
    have hbound_meas : Measurable bound := by
      have hm : Measurable (fun p : R3 × ℝ => 2 * raw.M h p.1 p.2 / p.2 ^ 5) :=
        (hM_meas.const_mul (2 : ℝ)).div (measurable_snd.pow_const 5)
      have heq : bound = (univ ×ˢ Ici tmin).indicator (fun p : R3 × ℝ => 2 * raw.M h p.1 p.2 / p.2 ^ 5) := by
        ext p; by_cases hp : p.2 ∈ Ici tmin <;> simp [bound, hp]
      rw [heq]; exact hm.indicator (MeasurableSet.univ.prod measurableSet_Ici)
    have hbound_nn : ∀ᵐ p : R3 × ℝ ∂raw.cylinder, 0 ≤ bound p := by
      filter_upwards [ae_cylinder_pos] with p hp
      dsimp [bound]
      by_cases htm : p.2 ∈ Ici tmin
      · rw [indicator_of_mem htm]
        exact div_nonneg (mul_nonneg zero_le_two (((h3 hh).2.2.2.2.2.2.1 p.2 hp.le).2.2 p.1).1)
          (pow_nonneg hp.le 5)
      · rw [indicator_of_notMem htm]
    have hbound_int : Integrable bound raw.cylinder := by
      refine ⟨hbound_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hbound_nn]
      unfold Units.cylinder
      rw [lintegral_prod_symm _ hbound_meas.ennreal_ofReal.aemeasurable]
      have hslice : ∀ t : ℝ, 0 < t →
          (∫⁻ y : R3, ENNReal.ofReal (bound (y, t)) ∂ν) =
            ENNReal.ofReal ((Ici tmin).indicator (fun t => 2 * m * t ^ (-2 : ℝ)) t) := by
        intro t ht
        by_cases htm : t ∈ Ici tmin
        · have hMt := ((h3 hh).2.2.2.2.2.2.1 t ht.le).1
          have hi : Integrable (fun y => 2 * raw.M h y t / t ^ 5) ν :=
            (hMt.1.const_mul 2).div_const (t ^ 5)
          have hnn : ∀ y, 0 ≤ 2 * raw.M h y t / t ^ 5 := fun y =>
            div_nonneg (mul_nonneg zero_le_two (((h3 hh).2.2.2.2.2.2.1 t ht.le).2.2 y).1)
              (pow_nonneg ht.le 5)
          simp only [bound, indicator_of_mem htm]
          rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn),
            integral_div, integral_const_mul, hMt.2,
            show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]]
          congr 1; field_simp [ht.ne']; ring
        · simp [bound, indicator_of_notMem htm]
      rw [setLIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hslice]
      have hi_t : IntegrableOn (fun t : ℝ => (Ici tmin).indicator (fun t => 2 * m * t ^ (-2 : ℝ)) t)
          (Ioi 0) volume := by
        have h1 := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) htmin).const_mul (2 * m)
        have h2 : Integrable ((Ioi tmin).indicator fun t : ℝ => 2 * m * t ^ (-2 : ℝ)) volume :=
          (integrable_indicator_iff measurableSet_Ioi).mpr h1
        refine h2.integrableOn.congr ?_
        have hne : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ tmin :=
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton tmin))
        filter_upwards [hne] with t ht
        by_cases hlt : tmin < t
        · rw [indicator_of_mem (show t ∈ Ioi tmin from hlt),
            indicator_of_mem (show t ∈ Ici tmin from le_of_lt hlt)]
        · have hnot : t ∉ Ici tmin := fun hm => hlt (lt_of_le_of_ne hm ht.symm)
          rw [indicator_of_notMem (show t ∉ Ioi tmin from hlt), indicator_of_notMem hnot]
      rw [← ofReal_integral_eq_lintegral_ofReal hi_t (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        change 0 ≤ (Ici tmin).indicator (fun t => 2 * m * t ^ (-2 : ℝ)) t
        by_cases htm : t ∈ Ici tmin
        · rw [indicator_of_mem htm]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt ht) _)
        · rw [indicator_of_notMem htm])]
      exact ENNReal.ofReal_lt_top
    have hsm_meas : Measurable (superMass h u) :=
      ((hM_meas.sub measurable_const).max measurable_const).div (measurable_snd.pow_const 5)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := raw.cylinder)
      (F := fun s p => raw.bKernel h s p)
      (F' := fun s p => 2 * superMass h s p)
      (bound := bound)
      (Ioi_mem_nhds (half_lt_self hu))
      (by
        filter_upwards [Ioi_mem_nhds (half_lt_self hu)] with s hs
        exact (hbKernel_meas s).aestronglyMeasurable)
      (hb₂_jensen u hu.le).1
      (hsm_meas.const_mul 2).aestronglyMeasurable
      (by
        filter_upwards [ae_cylinder_pos] with p hp s hs
        have hMnn : 0 ≤ raw.M h p.1 p.2 := (((h3 hh).2.2.2.2.2.2.1 p.2 hp.le).2.2 p.1).1
        have hMcap : raw.M h p.1 p.2 ≤ C * p.2 ^ 3 :=
          (((h3 hh).2.2.2.2.2.2.1 p.2 hp.le).2.2 p.1).2.trans (min_le_left _ _)
        dsimp [superMass]
        rw [abs_of_nonneg (mul_nonneg zero_le_two (div_nonneg (le_max_right _ _) (pow_nonneg hp.le 5)))]
        by_cases hMs : s < raw.M h p.1 p.2
        · have hge_tmin : tmin ≤ p.2 := by
            have h1 : tmin ^ 3 < p.2 ^ 3 := by
              have hC := hh.cap_pos
              have hs' : a₀ < s := hs
              rw [htmin3]; rw [div_lt_iff₀ hC]; linarith [hs'.trans hMs]
            by_contra hlt; push Not at hlt
            have := pow_le_pow_left₀ hp.le hlt.le 3
            linarith
          dsimp [bound]; rw [indicator_of_mem (show p.2 ∈ Ici tmin from hge_tmin)]
          have hsub_le : max (raw.M h p.1 p.2 - s) 0 ≤ raw.M h p.1 p.2 :=
            max_le (by linarith [ha₀.trans hs]) hMnn
          calc 2 * (max (raw.M h p.1 p.2 - s) 0 / p.2 ^ 5)
              = 2 * max (raw.M h p.1 p.2 - s) 0 / p.2 ^ 5 := by ring
            _ ≤ 2 * raw.M h p.1 p.2 / p.2 ^ 5 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le zero_le_two) (pow_nonneg hp.le 5)
        · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hMs)), zero_div, mul_zero]
          dsimp [bound]
          by_cases htm : p.2 ∈ Ici tmin
          · rw [indicator_of_mem htm]; exact div_nonneg (mul_nonneg zero_le_two hMnn) (pow_nonneg hp.le 5)
          · rw [indicator_of_notMem htm])
      hbound_int
      (by
        filter_upwards [ae_cylinder_pos] with p _ s _
        have hd := ((hasDerivAt_const s (raw.M h p.1 p.2 ^ 2)).sub
          (hasDerivAt_max_sub_sq (raw.M h p.1 p.2) s)).div_const (p.2 ^ 5)
        exact hd.congr_deriv (by unfold superMass; ring))
    have hsm_int : Integrable (superMass h u) raw.cylinder := by
      have h1 := hres.1.const_mul (1 / 2 : ℝ)
      exact h1.congr (ae_of_all _ fun p => by ring)
    refine ⟨hsm_int, ?_⟩
    have hB_eq : b₂ =ᶠ[𝓝 u] fun s => (4 / 9 : ℝ) * ∫ p, raw.bKernel h s p ∂raw.cylinder := by
      filter_upwards [Ioi_mem_nhds hu] with s hs
      dsimp [b₂]; unfold Units.B; rw [ite_eq_left (show 0 < s from hs), raw_fieldFactor_eq, mul_one]
    have h2 := (hres.2.const_mul (4 / 9 : ℝ)).congr_of_eventuallyEq hB_eq
    refine h2.congr_deriv ?_
    rw [integral_const_mul]; ring
  -- Second derivative of b₂
  have hb₂_hasDeriv2 : ∀ u : ℝ, 0 < u →
      HasDerivAt (deriv b₂) ((-2 / 9 : ℝ) * ∫ y, raw.q h u y ^ 4 ∂ν) u := by
    intro u hu
    set a₀ := min (u / 2) (m / 2)
    have ha₀_pos : 0 < a₀ := lt_min (half_pos hu) (half_pos hm_pos)
    have ha₀_lt_m : a₀ < m := (min_le_right _ _).trans_lt (half_lt_self hm_pos)
    have ha₀_lt_u : a₀ < u := (min_le_left _ _).trans_lt (half_lt_self hu)
    have hq4_a₀ : Integrable (fun y => raw.q h a₀ y ^ 4) ν := (hq_facts a₀ ha₀_pos).2.1
    -- Majorant: if a₀ < M(y, t) then t^(-5) else 0
    let maj : R3 × ℝ → ℝ := fun p => if a₀ < raw.M h p.1 p.2 then (p.2 ^ 5)⁻¹ else 0
    have hmaj_meas : Measurable maj :=
      Measurable.ite (measurableSet_lt (measurable_const (a := a₀)) hM_meas) (measurable_snd.pow_const 5).inv measurable_const
    have hmaj_nn : ∀ᵐ p : R3 × ℝ ∂raw.cylinder, 0 ≤ maj p := by
      filter_upwards [ae_cylinder_pos] with p hp
      dsimp [maj]; split_ifs <;> positivity
    have hmaj_int : Integrable maj raw.cylinder := by
      refine ⟨hmaj_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hmaj_nn]
      unfold Units.cylinder
      rw [lintegral_prod _ hmaj_meas.ennreal_ofReal.aemeasurable]
      have hfib : ∀ y : R3, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (maj (y, t))) =
          ENNReal.ofReal ((1 / 4 : ℝ) * raw.q h a₀ y ^ 4) := by
        intro y
        set r₀ := raw.r h a₀ y
        have hr₀ : 0 < r₀ := ((h4 hh).2.2.1 a₀ ⟨ha₀_pos, ha₀_lt_m⟩ y).2.2.2.1
        have hMr₀ : raw.M h y r₀ = a₀ := ((h4 hh).2.2.1 a₀ ⟨ha₀_pos, ha₀_lt_m⟩ y).2.2.2.2.1
        have hiff : ∀ t : ℝ, 0 < t → (a₀ < raw.M h y t ↔ r₀ < t) := by
          intro t ht
          have hst := ((h4 hh).1 y).1
          constructor
          · intro hlt; by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with rfl | htr
            · linarith
            · have hlt' : raw.M h y t < raw.M h y r₀ := hst ht hr₀ htr
              linarith
          · intro hlt; rw [← hMr₀]; exact hst hr₀ ht hlt
        have heq : EqOn (fun t => ENNReal.ofReal (maj (y, t)))
            ((Ioi r₀).indicator fun t => ENNReal.ofReal (t ^ (-5 : ℝ))) (Ioi 0) := by
          intro t ht
          dsimp [maj]
          by_cases hlt : r₀ < t
          · rw [ite_eq_left ((hiff t ht).mpr hlt), indicator_of_mem (show t ∈ Ioi r₀ from hlt)]
            congr 1
            rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt ht), Real.rpow_natCast]
          · rw [ite_eq_right (mt (hiff t ht).mp hlt), indicator_of_notMem (show t ∉ Ioi r₀ from hlt), ENNReal.ofReal_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioi heq, setLIntegral_indicator measurableSet_Ioi,
          inter_eq_left.mpr (show Ioi r₀ ⊆ Ioi (0 : ℝ) from fun t ht => hr₀.trans ht)]
        have hi5 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) hr₀
        rw [← ofReal_integral_eq_lintegral_ofReal hi5
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.rpow_nonneg (hr₀.trans ht).le _),
          integral_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) hr₀]
        congr 1
        rw [show (-5 : ℝ) + 1 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr₀.le, Real.rpow_natCast]
        unfold Units.q; rw [ite_eq_left ⟨ha₀_pos, ha₀_lt_m⟩, inv_pow]
        ring
      simp_rw [hfib]
      rw [← ofReal_integral_eq_lintegral_ofReal (hq4_a₀.const_mul (1 / 4 : ℝ))
        (ae_of_all _ fun y => by positivity)]
      exact ENNReal.ofReal_lt_top
    -- Direct DCT on difference quotients for s ↦ ∫ p, superMass h s p ∂raw.cylinder
    let g_lim : R3 × ℝ → ℝ := fun p => if u < raw.M h p.1 p.2 then -(p.2 ^ 5)⁻¹ else 0
    have hg_lim_int : Integrable g_lim raw.cylinder := by
      have hm : Measurable g_lim :=
        Measurable.ite (measurableSet_lt (measurable_const (a := u)) hM_meas)
          (measurable_neg.comp (measurable_inv.comp (measurable_snd.pow_const 5))) measurable_const
      refine hmaj_int.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_cylinder_pos] with p hp
      dsimp [g_lim, maj]
      split_ifs with h1 h2
      · rw [abs_neg, abs_of_nonneg (by positivity)]
      · exfalso; exact h2 (ha₀_lt_u.trans h1)
      · rw [abs_zero]; positivity
      · rw [abs_zero]
    have hsm_deriv : HasDerivAt (fun s => ∫ p, superMass h s p ∂raw.cylinder)
        (∫ p, g_lim p ∂raw.cylinder) u := by
      rw [hasDerivAt_iff_tendsto_slope]
      have heq : ∀ᶠ v in 𝓝[≠] u,
          slope (fun s => ∫ p, superMass h s p ∂raw.cylinder) u v =
            ∫ p, (v - u)⁻¹ * (superMass h v p - superMass h u p) ∂raw.cylinder := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha₀_lt_u)] with v hv
        rw [slope_def_field, div_eq_inv_mul, ← integral_sub (hb₂_hasDeriv v (ha₀_pos.trans hv)).1
          (hb₂_hasDeriv u hu).1, ← integral_const_mul]
      refine Tendsto.congr' (heq.mono fun v hv => hv.symm) ?_
      refine tendsto_integral_filter_of_dominated_convergence maj ?_ ?_ hmaj_int ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha₀_lt_u)] with v hv
        exact (((hb₂_hasDeriv v (ha₀_pos.trans hv)).1.sub (hb₂_hasDeriv u hu).1).const_mul _).aestronglyMeasurable
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha₀_lt_u), self_mem_nhdsWithin] with v hv hne
        filter_upwards [ae_cylinder_pos] with p hp
        dsimp [superMass, maj]
        have hfac : (v - u)⁻¹ * (max (raw.M h p.1 p.2 - v) 0 / p.2 ^ 5 - max (raw.M h p.1 p.2 - u) 0 / p.2 ^ 5) =
            ((max (raw.M h p.1 p.2 - v) 0 - max (raw.M h p.1 p.2 - u) 0) / (v - u)) * (p.2 ^ 5)⁻¹ := by
          field_simp [sub_ne_zero.mpr hne, (pow_pos hp 5).ne']
        rw [hfac, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hp.le 5))]
        by_cases hMa : a₀ < raw.M h p.1 p.2
        · rw [ite_eq_left hMa]
          have hlip : |max (raw.M h p.1 p.2 - v) 0 - max (raw.M h p.1 p.2 - u) 0| ≤ |v - u| := by
            rcases le_total (raw.M h p.1 p.2 - v) 0 with h1 | h1 <;>
              rcases le_total (raw.M h p.1 p.2 - u) 0 with h2 | h2
            · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
            · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2]
              have : raw.M h p.1 p.2 - u ≤ v - u := by linarith
              exact this.trans (le_abs_self _)
            · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1]
              have : raw.M h p.1 p.2 - v ≤ u - v := by linarith
              exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)
            · rw [max_eq_left h1, max_eq_left h2, show raw.M h p.1 p.2 - v - (raw.M h p.1 p.2 - u) = -(v - u) by ring,
                abs_neg]
          have hq1 : |max (raw.M h p.1 p.2 - v) 0 - max (raw.M h p.1 p.2 - u) 0| / |v - u| ≤ 1 :=
            (div_le_one (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr hlip
          rw [abs_div]
          exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg hp.le 5)) hq1
        · rw [ite_eq_right hMa]
          have hv' : a₀ < v := hv
          have hMv : raw.M h p.1 p.2 - v ≤ 0 := by linarith [le_of_not_gt hMa, hv']
          have hMu : raw.M h p.1 p.2 - u ≤ 0 := by linarith [le_of_not_gt hMa, ha₀_lt_u]
          rw [max_eq_right hMv, max_eq_right hMu, sub_self, zero_div, abs_zero, zero_mul]
      · have hae_ne : ∀ᵐ p : R3 × ℝ ∂raw.cylinder, raw.M h p.1 p.2 ≠ u := by
          rw [ae_iff]; simpa [Classical.not_not] using cylinder_level_measure_zero h4 hh u
        filter_upwards [ae_cylinder_pos, hae_ne] with p hp hne
        dsimp [superMass, g_lim]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [ite_eq_right (not_lt.mpr hlt.le)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with v hv
          rw [max_eq_right (sub_nonpos.mpr (le_of_lt hv)), max_eq_right (sub_nonpos.mpr hlt.le),
            zero_div, sub_self, mul_zero]
        · rw [ite_eq_left hgt]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt), self_mem_nhdsWithin] with v hv hvu
          rw [max_eq_left (sub_nonneg.mpr (le_of_lt hv)), max_eq_left (sub_nonneg.mpr hgt.le)]
          field_simp [sub_ne_zero.mpr hvu, (pow_pos hp 5).ne']
          ring
    -- Evaluate ∫ g_lim = -(1/4) ∫ q_u^4
    have hg_lim_val : (∫ p, g_lim p ∂raw.cylinder) = (-1 / 4 : ℝ) * ∫ y, raw.q h u y ^ 4 ∂ν := by
      unfold Units.cylinder
      rw [integral_prod _ hg_lim_int, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hum : u < m
      · set r₀ := raw.r h u y
        have hr₀ : 0 < r₀ := ((h4 hh).2.2.1 u ⟨hu, hum⟩ y).2.2.2.1
        have hMr₀ : raw.M h y r₀ = u := ((h4 hh).2.2.1 u ⟨hu, hum⟩ y).2.2.2.2.1
        have hiff : ∀ t : ℝ, 0 < t → (u < raw.M h y t ↔ r₀ < t) := by
          intro t ht
          have hst := ((h4 hh).1 y).1
          constructor
          · intro hlt; by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with rfl | htr
            · linarith
            · have hlt' : raw.M h y t < raw.M h y r₀ := hst ht hr₀ htr
              linarith
          · intro hlt; rw [← hMr₀]; exact hst hr₀ ht hlt
        have heq : EqOn (fun t => g_lim (y, t))
            ((Ioi r₀).indicator fun t => -(t ^ (-5 : ℝ))) (Ioi 0) := by
          intro t ht
          dsimp [g_lim]
          by_cases hlt : r₀ < t
          · rw [ite_eq_left ((hiff t ht).mpr hlt), indicator_of_mem (show t ∈ Ioi r₀ from hlt)]
            congr 1
            rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt ht), Real.rpow_natCast]
          · rw [ite_eq_right (mt (hiff t ht).mp hlt), indicator_of_notMem (show t ∉ Ioi r₀ from hlt)]
        dsimp only
        rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
          inter_eq_right.mpr (show Ioi r₀ ⊆ Ioi (0 : ℝ) from fun t ht => hr₀.trans ht), integral_neg,
          integral_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) hr₀,
          show (-5 : ℝ) + 1 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr₀.le, Real.rpow_natCast]
        unfold Units.q; rw [ite_eq_left ⟨hu, hum⟩, inv_pow]; ring
      · have hmu : m ≤ u := le_of_not_gt hum
        dsimp only
        rw [((h4 hh).2.2.2.2.2.1 u hmu y).1, zero_pow (by norm_num), mul_zero]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        have hMle : raw.M h y t ≤ m := (((h3 hh).2.2.2.2.2.2.1 t (le_of_lt ht)).2.2 y).2.trans (min_le_right _ _)
        dsimp [g_lim]; rw [ite_eq_right (not_lt.mpr (hMle.trans hmu))]
    have hdb2_eq : deriv b₂ =ᶠ[𝓝 u] fun s => (8 / 9 : ℝ) * ∫ p, superMass h s p ∂raw.cylinder := by
      filter_upwards [Ioi_mem_nhds hu] with s hs
      exact (hb₂_hasDeriv s hs).2.deriv
    have hd2 := (hsm_deriv.const_mul (8 / 9 : ℝ)).congr_of_eventuallyEq hdb2_eq
    refine hd2.congr_deriv ?_
    rw [hg_lim_val]; ring
  -- C² regularity of b₂ on Ioi 0 and continuity on Ici 0
  have hb₂_cd2 : ContDiffOn ℝ 2 b₂ (Ioi 0) := by
    have hq4_cont : ContinuousOn (fun u => (-2 / 9 : ℝ) * ∫ y, raw.q h u y ^ 4 ∂ν) (Ioi 0) := by
      intro u hu
      apply ContinuousAt.continuousWithinAt
      set a₀ := min (u / 2) (m / 2)
      have ha₀_pos : 0 < a₀ := lt_min (half_pos hu) (half_pos hm_pos)
      have ha₀_lt_u : a₀ < u := (min_le_left _ _).trans_lt (half_lt_self hu)
      have hq4_a₀ : Integrable (fun y => raw.q h a₀ y ^ 4) ν := (hq_facts a₀ ha₀_pos).2.1
      refine continuousAt_const.mul (continuousAt_of_dominated
        (bound := fun y => raw.q h a₀ y ^ 4) ?_ ?_ hq4_a₀ ?_)
      · filter_upwards [Ioi_mem_nhds ha₀_lt_u] with s hs
        exact (hq_facts s (ha₀_pos.trans hs)).2.1.aestronglyMeasurable
      · filter_upwards [Ioi_mem_nhds ha₀_lt_u] with s hs
        refine ae_of_all _ fun y => ?_
        have hqnn : 0 ≤ raw.q h s y := by
          unfold Units.q; split_ifs with hm
          · exact inv_nonneg.mpr ((h4 hh).2.2.1 s hm y).2.2.2.1.le
          · exact le_rfl
        rw [Real.norm_of_nonneg (pow_nonneg hqnn 4)]
        exact pow_le_pow_left₀ hqnn (hq_anti ha₀_pos (le_of_lt hs) y) 4
      · refine ae_of_all _ fun y => ?_
        have hc : ContinuousAt (fun s => raw.q h s y) u := by
          rcases lt_trichotomy u m with hlt | rfl | hgt
          · have hr_cont : ContinuousAt (fun s => raw.r h s y) u :=
              ContinuousAt.comp (f := fun s : ℝ => (s, y))
                ((h4 hh).2.1.continuousOn.continuousAt
                  ((isOpen_Ioo.preimage continuous_fst).mem_nhds
                    (show (u, y) ∈ {p : ℝ × R3 | p.1 ∈ Ioo 0 m} from ⟨hu, hlt⟩)))
                (continuousAt_id.prodMk (continuousAt_const (y := y)))
            refine (hr_cont.inv₀ ((h4 hh).2.2.1 u ⟨hu, hlt⟩ y).2.2.2.1.ne').congr ?_
            filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < u from hu) hlt] with s hs
            unfold Units.q; rw [ite_eq_left hs]; rfl
          · rw [ContinuousAt, ((h4 hh).2.2.2.2.2.1 m le_rfl y).1]
            have hsup : 𝓝[<] m ⊔ 𝓝[≥] m = 𝓝 m := by
              rw [← nhdsWithin_union, Iio_union_Ici, nhdsWithin_univ]
            rw [← hsup]
            refine Tendsto.sup ?_ ?_
            · refine (tendsto_inv_atTop_zero.comp ((h4 hh).1 y).2.2.2).congr' ?_
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hm_pos), self_mem_nhdsWithin] with s hs0 hsm
              dsimp only [Function.comp_apply]
              unfold Units.q; rw [ite_eq_left ⟨hs0, hsm⟩]
            · refine tendsto_const_nhds.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with s hs
              exact ((h4 hh).2.2.2.2.2.1 s hs y).1.symm
          · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
            filter_upwards [Ioi_mem_nhds hgt] with s hs
            exact ((h4 hh).2.2.2.2.2.1 s (le_of_lt hs) y).1.symm
        exact hc.pow 4
    have hdb2_cd1 : ContDiffOn ℝ 1 (deriv b₂) (Ioi 0) :=
      contDiffOn_succ_of_hasDerivAt_open isOpen_Ioi hb₂_hasDeriv2 (contDiffOn_zero.mpr hq4_cont)
    exact contDiffOn_succ_of_hasDerivAt_open isOpen_Ioi
      (fun u hu => (hb₂_hasDeriv u hu).2.deriv ▸ (hb₂_hasDeriv u hu).2) hdb2_cd1
  have hb₂_cont_Ici : ContinuousOn b₂ (Ici 0) := by
    intro u hu
    rcases eq_or_lt_of_le (show 0 ≤ u from hu) with rfl | hpos
    · rw [ContinuousWithinAt, hb₂0]
      have hlim : Tendsto (fun v => raw.power h * v ^ (2 / 3 : ℝ)) (𝓝[≥] 0) (𝓝 0) := by
        have h := (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))).const_mul (raw.power h)
        simpa [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using h
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with v hv
      rcases eq_or_lt_of_le (show 0 ≤ v from hv) with rfl | hvpos
      · rw [hb₂0, norm_zero]; exact mul_nonneg (positiveDensity_power_pos hh).le (by norm_num)
      · have hjb := (hb₂_jensen v hv).2 hvpos
        rw [Real.norm_of_nonneg hjb.1.le]; exact hjb.2
    · exact (hb₂_cd2.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hpos)).continuousWithinAt
  -- Assemble all conjuncts of L7Statement
  exact ⟨hz_cont_Ici, hz_cd1, hz0, hb₁_cont_Ici, hb₂_cont_Ici, hb₁0, hb₂0, hb₁_cd1, hb₂_cd2,
    hconst_ge_m,
    fun u hu => ⟨hrep_z u hu, hhpsi_int u hu, (hb₂_jensen u hu).1, hz_bound1 u hu⟩,
    hz_bound2,
    fun u hu => ⟨(hq_facts u hu).1, hz_hasDeriv u hu, (hq_facts u hu).2.2,
      (hb₂_hasDeriv u hu).1, (hq_facts u hu).2.1, hb₁_hasDeriv u hu,
      (hb₂_hasDeriv u hu).2, hb₂_hasDeriv2 u hu, ((hb₂_jensen u hu.le).2 hu).1,
      ((hb₂_jensen u hu.le).2 hu).2⟩⟩

end
end LiebOxford.Blueprint.C0.Y
