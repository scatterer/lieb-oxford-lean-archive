import LO_C0_Statement
import LO_C0_BaseHelpers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Consolidated module `LO_C0_Z_Setup`

Provides raw coordinate integration helpers (`integrable_raw_iff`, `raw_ball_one`, `raw_polar`,
`raw_polar_lintegral`), the bulk charge law (`l13Law`), and Euler weights (`eulerWeight`, `W`).
-/

section LO_C0_Z_Dual_sec

open MeasureTheory Set
open scoped ENNReal Gradient
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.Z

open _root_.LiebOxford.Blueprint.C0.Units (raw)

noncomputable section

local notation "ν" => Units.raw.space

theorem integrable_raw_iff {E : Type*} [NormedAddCommGroup E] {f : R3 → E} :
    Integrable f ν ↔ Integrable f volume :=
  integrable_smul_measure (by simpa using pow_pos c_pos 3) ENNReal.ofReal_ne_top

end

end LiebOxford.Blueprint.C0.Z

end LO_C0_Z_Dual_sec

section LO_C0_Z_Space_sec

open MeasureTheory Set
open scoped ENNReal
open Metric
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.BlueprintVerify.StoppingRadiusReduction (ballMass)
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Z

noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space

theorem raw_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : R3 → E) :
    (∫ x, f x ∂ν) = (c^3 : ℝ) • ∫ x, f x := by
  rw [Units.space, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg c_pos.le 3)]

theorem raw_dx_integrable {h : R3 → ℝ} (hi : Integrable h ν) :
    Integrable (raw.dxDensity h) volume := (integrable_raw_iff.mp hi).const_mul _

theorem raw_admissible {h : R3 → ℝ} (hi : Integrable h ν)
    {C : ℝ} (hC : ∀ y, h y ∈ Icc 0 C) : AdmissibleBg (raw.dxDensity h) :=
  ⟨fun y => mul_nonneg (pow_nonneg c_pos.le _) (hC y).1, raw_dx_integrable hi,
    ⟨c^3*C, fun y => mul_le_mul_of_nonneg_left (hC y).2 (pow_nonneg c_pos.le _)⟩⟩

theorem raw_pot_eq (h : R3 → ℝ) (y : R3) :
    raw.pot h y = ∫ x, h x * ‖y-x‖⁻¹ ∂ν := by
  rw [raw_integral]
  unfold Units.pot coulombPot
  simp only [Units.dxDensity, mul_assoc, integral_const_mul, smul_eq_mul]

theorem raw_pot_integrable {h : R3 → ℝ} (hh : AdmissibleBg (raw.dxDensity h)) (y : R3) :
    Integrable (fun x => h x * ‖y-x‖⁻¹) ν := by
  apply integrable_raw_iff.mpr
  have hi := (integrable_inv_norm_mul_of_admissibleBg hh y).const_mul ((c^3)⁻¹)
  simpa only [Units.dxDensity, ← mul_assoc, inv_mul_cancel₀ (pow_pos c_pos 3).ne', one_mul] using hi

theorem raw_pot_bound {h : R3 → ℝ} {C : ℝ} (hh : AdmissibleBg (raw.dxDensity h))
    (hC : ∀ y, h y ≤ C) (y : R3) : raw.pot h y ≤ (3/2)*C + raw.mass h := by
  -- Use the same near/far split as the verified Lebesgue bound, with the specified cap.
  have hi := integrable_inv_norm_mul_of_admissibleBg hh y
  let ball := Metric.ball y 1
  have hnear : (∫ x in ball, raw.dxDensity h x * ‖y-x‖⁻¹) ≤
      (c^3*C) * (2*Real.pi) := by
    have hik := integrableOn_ball_inv_norm_sub y y 1
    have hle : ∀ x ∈ ball, raw.dxDensity h x * ‖y-x‖⁻¹ ≤ (c^3*C)*‖y-x‖⁻¹ :=
      fun x _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hC x) (pow_nonneg c_pos.le _)) (inv_nonneg.mpr (norm_nonneg _))
    have h := setIntegral_mono_on hi.integrableOn (hik.const_mul _) measurableSet_ball hle
    rw [integral_const_mul, integral_ball_inv_norm_sub_eq y zero_le_one] at h
    simpa only [pow_one, one_pow, mul_one] using h
  have hfar : (∫ x in ballᶜ, raw.dxDensity h x * ‖y-x‖⁻¹) ≤ ∫ x, raw.dxDensity h x := by
    calc
      _ ≤ ∫ x in ballᶜ, raw.dxDensity h x := by
        apply setIntegral_mono_on hi.integrableOn hh.integrable.integrableOn measurableSet_ball.compl
        intro x hx
        have hd : 1 ≤ ‖y-x‖ := by
          have h : x ∉ Metric.ball y 1 := hx
          rwa [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at h
        exact mul_le_of_le_one_right (hh.nonneg x) (inv_le_one_of_one_le₀ hd)
      _ ≤ _ := setIntegral_le_integral hh.integrable (ae_of_all _ hh.nonneg)
  have he : (∫ x, raw.dxDensity h x) = raw.mass h := by
    rw [Units.mass, raw_integral]
    exact integral_const_mul _ _
  rw [he] at hfar
  have hc : c^3*C*(2*Real.pi) = (3/2)*C := by
    rw [c_cubed]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hc] at hnear
  unfold Units.pot coulombPot
  rw [← integral_add_compl measurableSet_ball hi]
  exact add_le_add hnear hfar

theorem raw_ballMass_eq (h : R3 → ℝ) (y : R3) (t : ℝ) :
    raw.M h y t = ∫ x in Metric.ball y t, h x ∂ν := by
  unfold Units.M ballMass Units.space
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg c_pos.le 3)]
  exact integral_const_mul _ _

theorem raw_ball_one (y : R3) : ν (Metric.ball y 1) = 1 := by
  rw [Units.space, smul_apply, smul_eq_mul, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_mul (pow_nonneg c_pos.le 3), c_cubed]
  have h : (3 / (4*Real.pi)) * (Real.pi * 4 / 3) = 1 := by
    field_simp [Real.pi_ne_zero]
  rw [h, ENNReal.ofReal_one]

theorem raw_polar {f : R3 → ℝ} (hf : Integrable f ν) (y : R3) :
    (∫ x, f x ∂ν) = ∫ r in Ioi (0 : ℝ), 3*r^2 *
      ∫ ω : Metric.sphere (0 : R3) 1, f (y+r • (ω : R3)) ∂unitSphereMeasure := by
  rw [raw_integral, smul_eq_mul, N.integral_polar_center_R3 (integrable_raw_iff.mp hf),
    ← mul_assoc, ← integral_const_mul]
  have hc : c^3*(4*Real.pi) = 3 := by rw [c_cubed]; field_simp [Real.pi_ne_zero]
  rw [hc]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => (mul_assoc _ _ _).symm


/-- Raw polar coordinates for nonnegative measurable densities, allowing an infinite integral. -/
theorem raw_polar_lintegral {f : R3 → ℝ≥0∞} (hf : Measurable f) (y : R3) :
    (∫⁻ x, f x ∂ν) = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (3*r^2) *
      ∫⁻ ω : Metric.sphere (0 : R3) 1, f (y+r • (ω : R3)) ∂unitSphereMeasure := by
  let S := Metric.sphere (0:R3) 1
  let V := ({(0:R3)}ᶜ : Set R3)
  let R := Ioi (0:ℝ)
  let g : R3 → ℝ≥0∞ := fun x => f (y+x)
  let gp : S × R → ℝ≥0∞ := fun p => f (y+(p.2:ℝ) • (p.1:R3))
  let sphereVol := (volume : Measure R3).toSphere
  let rayVol := Measure.volumeIoiPow 2
  have hgp : Measurable gp :=
    hf.comp (by fun_prop : Measurable fun p : S × R => y + (p.2 : ℝ) • (p.1 : R3))
  have hdim : Module.finrank ℝ R3 - 1 = 2 := by simp
  have hcomp : ∀ x : V, gp (homeomorphUnitSphereProd R3 x) = g x := by
    intro x
    dsimp only [gp, g]
    rw [← homeomorphUnitSphereProd_symm_apply_coe R3 (homeomorphUnitSphereProd R3 x),
      Homeomorph.symm_apply_apply]
  have hpolar : (∫⁻ x : R3, g x) = ∫⁻ p, gp p ∂(sphereVol.prod rayVol) := by
    have hpres := (volume : Measure R3).measurePreserving_homeomorphUnitSphereProd
    have he := hpres.lintegral_comp hgp
    simp_rw [hcomp, hdim] at he
    rw [← he, lintegral_subtype_comap (measurableSet_singleton (0:R3)).compl,
      restrict_compl_singleton]
  have hrays : (∫⁻ r : R, ∫⁻ ω : S, gp (ω,r) ∂sphereVol ∂rayVol) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2) *
        (ENNReal.ofReal (4*Real.pi) * ∫⁻ ω : S, f (y+r • (ω:R3)) ∂unitSphereMeasure) := by
    unfold rayVol Measure.volumeIoiPow
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hgp.lintegral_prod_left']
    rw [← lintegral_subtype_comap measurableSet_Ioi]
    apply lintegral_congr
    intro r
    dsimp only [Pi.mul_apply, sphereVol, gp]
    rw [toSphere_eq_smul_unitSphereMeasure, lintegral_smul_measure, smul_eq_mul]
  rw [Units.space, lintegral_smul_measure, smul_eq_mul,
    ← (measurePreserving_add_left (volume : Measure R3) y).lintegral_comp hf]
  change ENNReal.ofReal (c^3) * (∫⁻ x : R3, g x) = _
  rw [hpolar, lintegral_prod_symm' _ hgp, hrays,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro r
  have hnorm : (c^3*r^2)*(4*Real.pi) = 3*r^2 := by
    rw [c_cubed]
    field_simp [Real.pi_ne_zero]
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul (pow_nonneg c_pos.le 3),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg c_pos.le 3) (sq_nonneg r)), hnorm]

end

end LiebOxford.Blueprint.C0.Z

end LO_C0_Z_Space_sec

section LO_C0_Z_Law_sec

open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Z

noncomputable section

private theorem bulkLaw_eq_zero {u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) :
    bulkLaw u = 0 := ite_eq_right hu

theorem bulkLaw_continuousOn : ContinuousOn bulkLaw (Ioi 0) := by
  let f : ℝ → ℝ := fun u => (u ^ (-(2 / 3 : ℝ)) - 1) / 2
  have hf : ContinuousOn f (Ioi 0) :=
    ((continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt hu)).sub continuousOn_const).div_const _
  have hg : ContinuousOn (fun u => if u ≤ 1 then f u else 0) (Ioi 0) :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      (continuousOn_iff_continuous_domRestrict.mp hf).if_le continuous_const
        continuous_subtype_val continuous_const (by
          intro u he
          change (u : ℝ) = 1 at he
          change f (u : ℝ) = 0
          simp [he, f])
  refine hg.congr fun u hu => ?_
  rcases lt_trichotomy u 1 with h | rfl | h
  · simp [bulkLaw, f, show 0 < u from hu, h, h.le]
  · norm_num [bulkLaw, f]
  · simp [bulkLaw, h.not_gt, h.not_ge]

theorem primF_bulk_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt (primF bulkLaw) (bulkLaw u) u :=
  intervalIntegral.integral_hasDerivAt_right S.bulkLaw_integrable.intervalIntegrable
    S.bulkLaw_integrable.aestronglyMeasurable.stronglyMeasurableAtFilter
    (bulkLaw_continuousOn.continuousAt (Ioi_mem_nhds hu))

private theorem primF_bulk_contDiffOn : ContDiffOn ℝ 1 (primF bulkLaw) (Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun u hu => (primF_bulk_hasDerivAt hu).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact bulkLaw_continuousOn.congr fun _ hu => (primF_bulk_hasDerivAt hu).deriv

private theorem chargeMeasure_probability : IsProbabilityMeasure chargeMeasure := by
  refine ⟨?_⟩
  rw [chargeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal S.bulkLaw_integrable (ae_of_all _ S.bulkLaw_nonneg),
    S.bulkLaw_integral, ENNReal.ofReal_one]

private theorem chargeMeasure_interior : chargeMeasure (Ioo (0 : ℝ) 1) = 1 := by
  rw [chargeMeasure, withDensity_apply _ measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal S.bulkLaw_integrable.integrableOn
      (ae_of_all _ S.bulkLaw_nonneg)]
  have h : (∫ u in Ioo (0 : ℝ) 1, bulkLaw u) = primF bulkLaw 1 := by
    rw [primF, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [h, C.primF_bulk_of_ge_one le_rfl, ENNReal.ofReal_one]

private theorem primF_zero_of_nonpos {f : ℝ → ℝ} {u : ℝ} (hu : u ≤ 0)
    (hf : ∀ s ≤ 0, f s = 0) : primF f u = 0 := by
  unfold primF
  rw [intervalIntegral.integral_of_ge hu]
  rw [setIntegral_eq_zero_of_forall_eq_zero (fun s (hs : s ∈ Ioc u 0) => hf s hs.2), neg_zero]

theorem l13Law : L13LawStatement := by
  refine ⟨⟨S.bulkLaw_integrable, S.bulkLaw_integral⟩, chargeMeasure_probability,
    chargeMeasure_interior, S.bulkLaw_nonneg, primF_bulk_contDiffOn, ?_,
    fun _ hu => C.primF_bulk_of_ge_one hu, ?_, ?_, ?_⟩
  · intro u hu
    rw [C.primF_bulk_of_Icc hu]
    ring
  · intro u hu
    obtain ⟨h0, h1⟩ := C.primF_bulk_bounds hu
    refine ⟨h0, le_min h1 ?_⟩
    by_cases hu1 : u ≤ 1
    · rw [C.primF_bulk_of_Icc ⟨hu, hu1⟩]
      linarith
    · rw [C.primF_bulk_of_ge_one (le_of_not_ge hu1)]
      have hr := Real.rpow_le_rpow zero_le_one (le_of_not_ge hu1) (by norm_num : (0 : ℝ) ≤ 1/3)
      rw [Real.one_rpow] at hr
      linarith
  · intro j
    exact ⟨C.cutoff_integrable _, (S.bulkCutoffLaw j).smooth, rfl,
      fun u => ⟨(S.bulkCutoffLaw j).nonneg u, S.bulkCutoffLaw_le_bulkLaw j u⟩⟩
  · intro u
    refine ⟨S.bulkCutoffLaw_monotone u, S.bulkCutoffLaw_tendsto u, ?_⟩
    by_cases hu : 0 ≤ u
    · refine ⟨?_, ?_⟩
      · intro i j hij
        exact intervalIntegral.integral_mono_on hu (C.cutoff_integrable _).intervalIntegrable
          (C.cutoff_integrable _).intervalIntegrable fun s _ => S.bulkCutoffLaw_monotone s hij
      · simp only [primF, intervalIntegral.integral_of_le hu]
        exact tendsto_integral_of_dominated_convergence bulkLaw
          (fun j => (S.bulkCutoffLaw j).smooth.continuous.aestronglyMeasurable)
          S.bulkLaw_integrable.integrableOn
          (fun j => ae_of_all _ fun s => by
            rw [Real.norm_of_nonneg ((S.bulkCutoffLaw j).nonneg s)]
            exact S.bulkCutoffLaw_le_bulkLaw j s)
          (ae_of_all _ S.bulkCutoffLaw_tendsto)
    · have hcut (j : ℕ) : primF (S.bulkCutoffLaw j).f u = 0 :=
        primF_zero_of_nonpos (le_of_not_ge hu) fun _ hs => C.cutoff_eq_zero_of_le_zero _ hs
      have hbulk : primF bulkLaw u = 0 :=
        primF_zero_of_nonpos (le_of_not_ge hu) fun _ hs => bulkLaw_eq_zero (fun hp => hs.not_gt hp.1)
      simp only [hcut, hbulk]
      exact ⟨monotone_const, tendsto_const_nhds⟩

end

end LiebOxford.Blueprint.C0.Z

end LO_C0_Z_Law_sec

section LO_C0_Z_Weights_sec

open MeasureTheory Set
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Z

noncomputable section

local notation "du" => volume.restrict (Ioo (0 : ℝ) 1)

/-- The bulk law and its square, multiplied by the Euler reference curve. -/
def eulerWeight (u : ℝ) : ℝ := (bulkLaw u + bulkLaw u ^ 2) * u ^ (2 / 3 : ℝ)

theorem eulerWeight_nonneg (u : ℝ) : 0 ≤ eulerWeight u := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · exact mul_nonneg (add_nonneg (S.bulkLaw_nonneg u) (sq_nonneg _))
      (Real.rpow_nonneg hu.1.le _)
  · simp [eulerWeight, show bulkLaw u = 0 from ite_eq_right hu]

theorem eulerWeight_eq {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    eulerWeight u = (u ^ (-2 / 3 : ℝ) - u ^ (2 / 3 : ℝ)) / 4 := by
  have hc : u ^ (-2 / 3 : ℝ) * u ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hu.1]
    norm_num
  rw [eulerWeight, bulkLaw, ite_eq_left (show 0 < u ∧ u < 1 from hu), show -(2/3 : ℝ) = -2/3 by ring]
  linear_combination (u ^ (-2/3 : ℝ) / 4) * hc

theorem integral_Ioo_as_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ u in Ioo a b, f u) = ∫ u in a..b, f u := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

theorem integrableOn_Ioo_iff_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn f (Ioo a b) ↔ IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo]

theorem eulerWeight_integrates : Integrates du eulerWeight (3/5) := by
  have hi₁ : IntervalIntegrable (fun u : ℝ => u ^ (-2/3 : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi₂ : IntervalIntegrable (fun u : ℝ => u ^ (2/3 : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcongr : EqOn eulerWeight (fun u => (u ^ (-2/3 : ℝ) - u ^ (2/3 : ℝ)) / 4)
      (Ioo 0 1) := fun _ hu => eulerWeight_eq hu
  refine ⟨((integrableOn_Ioo_iff_interval zero_le_one).mpr ((hi₁.sub hi₂).div_const 4)).congr_fun
    (fun _ hu => (hcongr hu).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_Ioo_as_interval zero_le_one,
    intervalIntegral.integral_div, intervalIntegral.integral_sub hi₁ hi₂,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -2/3)),
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 2/3))]
  norm_num [Real.zero_rpow, Real.one_rpow]

theorem W_continuous : Continuous W := by
  unfold W
  fun_prop (disch := norm_num)

theorem W_zero : W 0 = 0 := by norm_num [W, Real.zero_rpow]

theorem W_as_integral {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun u => eulerWeight u * (1-t/u)) (Ioo t 1) ∧
    W t = 2*t ^ (1/3 : ℝ) * ∫ u in Ioo t 1, eulerWeight u * (1-t/u) := by
  have hinterval : (0 : ℝ) ∉ uIcc t 1 := by
    rw [uIcc_of_le ht.2]
    exact fun h => ht.1.not_ge h.1
  have hsub (u : ℝ) (hu : u ∈ Ioo t 1) :
      eulerWeight u * (1-t/u) =
        (u ^ (-2/3 : ℝ) - u ^ (2/3 : ℝ) - t * u ^ (-5/3 : ℝ) + t * u ^ (-1/3 : ℝ)) / 4 := by
    have hu0 := ht.1.trans hu.1
    have h₁ : u ^ (-2/3 : ℝ) / u = u ^ (-5/3 : ℝ) := by
      rw [← Real.rpow_sub_one hu0.ne']
      norm_num
    have h₂ : u ^ (2/3 : ℝ) / u = u ^ (-1/3 : ℝ) := by
      rw [← Real.rpow_sub_one hu0.ne']
      norm_num
    rw [eulerWeight_eq ⟨hu0, hu.2⟩, mul_sub, mul_one]
    rw [show (u^(-2/3 : ℝ)-u^(2/3 : ℝ))/4*(t/u) =
      t/4 * (u^(-2/3 : ℝ)/u-u^(2/3 : ℝ)/u) by ring, h₁, h₂]
    ring
  have hi (r : ℝ) : IntervalIntegrable (fun u : ℝ => u ^ r) volume t 1 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hinterval)
  have hr (r : ℝ) (hne : r ≠ -1) :
      (∫ u in t..1, u ^ r) = (1 - t^(r+1))/(r+1) := by
    rw [integral_rpow (Or.inr ⟨hne, hinterval⟩), Real.one_rpow]
  refine ⟨?_, ?_⟩
  · have h := (((hi (-2/3)).sub (hi (2/3))).sub ((hi (-5/3)).const_mul t)).add
      ((hi (-1/3)).const_mul t)
    exact ((integrableOn_Ioo_iff_interval ht.2).mpr (h.div_const 4)).congr_fun
      (fun u hu => (hsub u hu).symm) measurableSet_Ioo
  · rw [setIntegral_congr_fun measurableSet_Ioo hsub, integral_Ioo_as_interval ht.2,
      intervalIntegral.integral_div,
      intervalIntegral.integral_add
        (((hi (-2/3)).sub (hi (2/3))).sub ((hi (-5/3)).const_mul t))
        ((hi (-1/3)).const_mul t),
      intervalIntegral.integral_sub ((hi (-2/3)).sub (hi (2/3))) ((hi (-5/3)).const_mul t),
      intervalIntegral.integral_sub (hi (-2/3)) (hi (2/3))]
    simp only [intervalIntegral.integral_const_mul, hr _ (by norm_num : (-2/3 : ℝ) ≠ -1),
      hr _ (by norm_num : (2/3 : ℝ) ≠ -1), hr _ (by norm_num : (-5/3 : ℝ) ≠ -1),
      hr _ (by norm_num : (-1/3 : ℝ) ≠ -1)]
    rw [show (-2/3 : ℝ)+1 = 1/3 by norm_num, show (2/3 : ℝ)+1 = 5/3 by norm_num,
      show (-5/3 : ℝ)+1 = -(2/3) by norm_num, show (-1/3 : ℝ)+1 = 2/3 by norm_num,
      Real.rpow_neg ht.1.le]
    have h₂ : (t ^ (1/3 : ℝ)) ^ 2 = t ^ (2/3 : ℝ) := by
      simpa using C.rpow_third_pow ht.1.le 2
    have h₅ : (t ^ (1/3 : ℝ)) ^ 5 = t ^ (5/3 : ℝ) := by
      simpa using C.rpow_third_pow ht.1.le 5
    rw [W, ← h₂, ← h₅]
    set z := t ^ (1/3 : ℝ)
    have hz : 0 < z := Real.rpow_pos_of_pos ht.1 _
    have ht3 : t = z ^ 3 := (C.rpow_third_cube ht.1.le).symm
    rw [ht3]
    field_simp [hz.ne']
    ring

theorem W_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    W t ∈ Icc 0 ((6/5)*t ^ (1/3 : ℝ)) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [W_zero]
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht.2⟩
  obtain ⟨hi, hval⟩ := W_as_integral ht'
  have hnonneg (u : ℝ) (hu : u ∈ Ioo t 1) : 0 ≤ eulerWeight u * (1-t/u) := by
    have hu0 := ht0.trans hu.1
    exact mul_nonneg (eulerWeight_nonneg u) (sub_nonneg.mpr ((div_le_one hu0).mpr hu.1.le))
  have hdom : (∫ u in Ioo t 1, eulerWeight u * (1-t/u)) ≤ 3/5 := calc
    _ ≤ ∫ u in Ioo t 1, eulerWeight u := by
      have hsubset : Ioo t 1 ⊆ Ioo (0 : ℝ) 1 := fun _ hu => ⟨ht0.trans hu.1, hu.2⟩
      have hweight : IntegrableOn eulerWeight (Ioo (0:ℝ) 1) := eulerWeight_integrates.1
      refine setIntegral_mono_on hi (hweight.mono_set hsubset)
        measurableSet_Ioo fun u hu => ?_
      exact mul_le_of_le_one_right (eulerWeight_nonneg u)
        (sub_le_self _ (div_nonneg ht0.le (ht0.trans hu.1).le))
    _ ≤ ∫ u, eulerWeight u ∂du := by
      have hsubset : Ioo t 1 ⊆ Ioo (0 : ℝ) 1 := fun _ hu => ⟨ht0.trans hu.1, hu.2⟩
      rw [← Measure.restrict_restrict_of_subset hsubset]
      exact setIntegral_le_integral eulerWeight_integrates.1 (ae_of_all _ eulerWeight_nonneg)
    _ = _ := eulerWeight_integrates.2
  rw [hval]
  refine ⟨mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo hnonneg), ?_⟩
  calc
    _ ≤ (2*t^(1/3 : ℝ))*(3/5) := mul_le_mul_of_nonneg_left hdom (by positivity)
    _ = _ := by ring

end

end LiebOxford.Blueprint.C0.Z

end LO_C0_Z_Weights_sec
