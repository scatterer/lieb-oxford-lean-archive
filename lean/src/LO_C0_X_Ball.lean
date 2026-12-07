import LO_C0_Statement
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Consolidated module `LO_C0_X_Ball`

Combines: `LO_C0_X_Density`, `LO_C0_X_Ball`, `LO_C0_X_Layer`, `LO_C0_X_Mixed`, `LO_C0_X_Calculus`, `LO_C0_X_Primitive`.
-/

section LO_C0_X_Density_sec

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

theorem density_integrable_volume {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) :
    Integrable h volume := by
  have hw := integrable_one_add_norm (E := R3) (μ := volume) (r := 8) (by norm_num)
  refine (hw.const_mul A).mono' hh.smooth.continuous.aestronglyMeasurable (.of_forall fun y => ?_)
  simpa only [norm_iteratedFDeriv_zero, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y‖),
    Real.rpow_ofNat, div_eq_mul_inv] using hh.decay_bound 0 (by decide) y

theorem raw_integral_pos {f : R3 → ℝ} (hi : Integrable f raw.space) (hp : ∀ y, 0 < f y) :
    0 < ∫ y, f y ∂raw.space := by
  rw [integral_pos_iff_support_of_nonneg (fun y => (hp y).le) hi]
  have hs : Function.support f = univ := Set.eq_univ_of_forall fun y => (hp y).ne'
  rw [hs, Units.space, smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (pow_pos c_pos 3),
    (Metric.measure_ball_pos volume (0 : R3) zero_lt_one).trans_le (measure_mono (subset_univ _))⟩

theorem densityIntegrability : DensityIntegrabilityStatement := by
  intro h C A hh
  have hi : Integrable h raw.space := (density_integrable_volume hh).smul_measure ENNReal.ofReal_ne_top
  have bound (y : R3) : h y ^ (4 / 3 : ℝ) ≤ C ^ (1 / 3 : ℝ) * h y := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add (hh.pos y), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hh.pos y).le (hh.bounded y)
      (by norm_num)) (hh.pos y).le
  have hp (y : R3) := Real.rpow_pos_of_pos (hh.pos y) (4 / 3 : ℝ)
  have hc := hi.const_mul (C ^ (1 / 3 : ℝ))
  have hpower : Integrable (fun y => h y ^ (4 / 3 : ℝ)) raw.space := by
    apply hc.mono' ((hh.smooth.continuous.measurable.pow_const _).aestronglyMeasurable)
    exact .of_forall fun y => by simpa only [Real.norm_of_nonneg (hp y).le] using bound y
  refine ⟨hi, hpower, raw_integral_pos hi hh.pos, raw_integral_pos hpower hp, ?_⟩
  simpa only [Units.power, Units.mass, integral_const_mul] using integral_mono hpower hc bound

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Density_sec

section LO_C0_X_Ball_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.BlueprintVerify.StoppingRadiusReduction
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

theorem raw_mass_eq (h : R3 → ℝ) : raw.mass h = ∫ z, raw.dxDensity h z := by
  simp [Units.mass, Units.space, Units.dxDensity, integral_smul_measure, integral_const_mul,
    ENNReal.toReal_ofReal (pow_nonneg c_pos.le 3), smul_eq_mul]

theorem sphere_smooth {n : ℕ} {h : R3 → ℝ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun p : R3 × ℝ => sphereMean h p.1 p.2) ∧
    ContDiff ℝ n (fun p : R3 × ℝ => sphereMoment h p.1 p.2) := by
  have hf : ContDiff ℝ n (fun p : (R3 × ℝ) × R3 => h (p.1.1 + p.1.2 • p.2)) :=
    hh.comp ((contDiff_fst.comp contDiff_fst).add ((contDiff_snd.comp contDiff_fst).smul contDiff_snd))
  exact ⟨A.contDiff_compact_integral n isCompact_univ (.of_forall fun _ => mem_univ _)
      continuous_subtype_val hf,
    A.contDiff_compact_integral n isCompact_univ (.of_forall fun _ => mem_univ _)
      continuous_subtype_val (hf.smul contDiff_snd)⟩

theorem raw_P_eq (h : R3 → ℝ) (y : R3) (t : ℝ) :
    raw.P h y t = 3 * t^2 * sphereMean h y t := by
  simp only [Units.P, Units.dxDensity, flux, sphereMean, integral_const_mul, c_cubed]
  field_simp

theorem raw_V_eq (h : R3 → ℝ) (y : R3) (t : ℝ) :
    raw.V h y t = (3 * t^2) • sphereMoment h y t := by
  have he (ω : A.Sphere) : (c^3 * h (y + t • (ω : R3))) • (ω : R3)
      = c^3 • (h (y + t • (ω : R3)) • (ω : R3)) := mul_smul _ _ _
  simp only [Units.V, Units.dxDensity, dipole, sphereMoment, he, integral_smul]
  rw [smul_smul]
  congr 1
  rw [c_cubed]
  field_simp

theorem integral_unit_direction : (∫ ω : A.Sphere, (ω : R3) ∂unitSphereMeasure) = 0 := by
  have hd := A.ballMass_center A.gauss_ball (contDiff_const (c := (1 : ℝ))) (0 : R3) zero_lt_one
  have he : (fun z : R3 => ballMass (fun _ => 1) z 1) = fun _ => (4/3 : ℝ) * Real.pi := by
    funext z
    simp [ballMass_const _ _ zero_le_one]
  rw [he] at hd
  have hzero : dipole (fun _ => 1) (0 : R3) 1 = 0 := by
    have hgrad : HasGradientAt (fun _ : R3 => (4/3 : ℝ) * Real.pi)
        (dipole (fun _ => 1) 0 1) 0 := hd
    simpa using hgrad.gradient.symm
  simpa [dipole, Real.pi_ne_zero] using hzero

theorem moment_lt_mean {h : R3 → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z) (y : R3) (t : ℝ) :
    ‖sphereMoment h y t‖ < sphereMean h y t := by
  let f (ω : A.Sphere) := h (y + t • (ω : R3))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hne : (univ : Set A.Sphere).Nonempty := ⟨⟨e0R3, by simp [norm_e0R3]⟩, mem_univ _⟩
  obtain ⟨v, _, hv⟩ := isCompact_univ.exists_isMinOn hne hf.continuousOn
  have hmin (ω : A.Sphere) : f v ≤ f ω := hv (mem_univ ω)
  have he : (∫ ω : A.Sphere, (f ω - f v) • (ω : R3) ∂unitSphereMeasure) = sphereMoment h y t := by
    simp_rw [sub_smul]
    rw [integral_sub (A.sphere_integrable (by fun_prop : Continuous fun ω : A.Sphere => f ω • (ω : R3)))
      (A.sphere_integrable (by fun_prop : Continuous fun ω : A.Sphere => f v • (ω : R3))), integral_smul,
      integral_unit_direction, smul_zero, sub_zero]
    rfl
  rw [← he]
  calc
    _ ≤ ∫ ω : A.Sphere, ‖(f ω - f v) • (ω : R3)‖ ∂unitSphereMeasure := norm_integral_le_integral_norm _
    _ = sphereMean h y t - f v := by
      simp only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hmin _)), norm_eq_of_mem_sphere,
        mul_one, integral_sub (A.sphere_integrable hf) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      rfl
    _ < sphereMean h y t := sub_lt_self _ (hp _)

theorem raw_P_pos {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) (y : R3) {t : ℝ}
    (ht : 0 < t) : 0 < raw.P h y t := by
  rw [raw_P_eq]
  exact mul_pos (by positivity) ((norm_nonneg _).trans_lt (moment_lt_mean hh.smooth.continuous hh.pos y t))

theorem raw_M_cap_on {h : R3 → ℝ} (hc : Continuous h) (y : R3) {t D : ℝ} (ht : 0 ≤ t)
    (hD : ∀ z ∈ ball y t, h z ≤ D) : raw.M h y t ≤ D * t^3 := by
  calc
    _ ≤ ballMass (fun _ => c^3 * D) y t :=
      setIntegral_mono_on (integrableOn_ball_of_continuous (continuous_const.mul hc) y t)
        (integrableOn_ball_of_continuous continuous_const y t) measurableSet_ball
        (fun z hz => mul_le_mul_of_nonneg_left (hD z hz) (pow_nonneg c_pos.le 3))
    _ = _ := by rw [ballMass_const _ _ ht, c_cubed]; field_simp

theorem raw_M_deriv {h : R3 → ℝ} (hc : Continuous h) (y : R3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (raw.M h y) (raw.P h y t) t := A.ballMass_radius (continuous_const.mul hc) y ht

theorem raw_M_grad {h : R3 → ℝ} (hc : ContDiff ℝ 1 h) (y : R3) {t : ℝ} (ht : 0 < t) :
    HasGradientAt (fun z => raw.M h z t) (raw.V h y t) y :=
  A.ballMass_center A.gauss_ball (contDiff_const.mul hc) y ht

theorem raw_V_lt_P {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) (y : R3) {t : ℝ}
    (ht : 0 < t) : ‖raw.V h y t‖ < raw.P h y t := by
  rw [raw_V_eq, raw_P_eq, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 3*t^2)]
  exact mul_lt_mul_of_pos_left (moment_lt_mean hh.smooth.continuous hh.pos y t) (by positivity)

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Ball_sec

section LO_C0_X_Layer_sec

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
open LiebOxford.BlueprintVerify.StoppingRadiusReduction
open LiebOxford.BlueprintVerify.ObstacleLift
namespace LiebOxford.Blueprint.C0.X
noncomputable section

theorem inverse_square_tail {d : ℝ} (hd : 0 < d) :
    Integrates (volume.restrict (Ioi d)) (fun t : ℝ => (t^2)⁻¹) d⁻¹ := by
  have he : EqOn (fun t : ℝ => t^(-(2 : ℝ))) (fun t => (t^2)⁻¹) (Ioi d) :=
    fun t ht => by simp only [Real.rpow_neg (hd.trans ht).le, Real.rpow_ofNat]
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hd).congr_fun he measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi he).symm.trans ?_⟩
  rw [integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hd]
  norm_num [Real.rpow_neg_one]

private lemma layer_fiber {d : ℝ} (hd : 0 < d) (v : ℝ) :
    Integrates (volume.restrict (Ioi (0 : ℝ)))
      (fun t => if d < t then v / t^2 else 0) (v*d⁻¹) := by
  let F (t : ℝ) := v * (t^2)⁻¹
  have hi := (inverse_square_tail hd).1.const_mul v
  have he : (fun t => if d < t then v / t^2 else 0) = (Ioi d).indicator F := by
    funext t
    simp only [indicator, mem_Ioi, F, div_eq_mul_inv]
  rw [he]
  refine ⟨(IntegrableOn.integrable_indicator hi measurableSet_Ioi).integrableOn, ?_⟩
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hd.le)]
  exact (integral_const_mul v _).trans (congrArg (v * ·) (inverse_square_tail hd).2)

theorem newton_layer {g : R3 → ℝ} (hg : Measurable g) (x : R3)
    (hk : Integrable (fun z => g z * ‖x-z‖⁻¹) volume) :
    Integrates (volume.restrict (Ioi (0 : ℝ))) (fun t => ballMass g x t / t^2) (coulombPot g x) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (p : ℝ × R3) := if ‖x-p.2‖ < p.1 then g p.2 / p.1^2 else 0
  have hm : Measurable F := ((hg.comp measurable_snd).div (measurable_fst.pow_const 2)).ite
    (measurableSet_lt (measurable_const.sub measurable_snd).norm measurable_fst) measurable_const
  have hn : ∀ᵐ z : R3, 0 < ‖x-z‖ := (volume.ae_ne x).mono fun z hz =>
    norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  have hv {z : R3} (hz : 0 < ‖x-z‖) : Integrates μ (fun t => F (t,z)) (g z * ‖x-z‖⁻¹) :=
    by simpa only [F, μ] using layer_fiber hz (g z)
  have hi : Integrable F (μ.prod volume) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨hn.mono fun z hz => (hv hz).1, hk.norm.congr ?_⟩
    filter_upwards [hn] with z hz
    have he (t : ℝ) : ‖F (t,z)‖ = if ‖x-z‖ < t then ‖g z‖/t^2 else 0 := by
      by_cases ht : ‖x-z‖ < t <;> simp [F, ht, norm_div, Real.norm_of_nonneg (sq_nonneg _)]
    simp_rw [he]
    rw [(layer_fiber hz ‖g z‖).2, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le)]
  have hs (t : ℝ) : (∫ z, F (t,z)) = ballMass g x t / t^2 := by
    have he : (fun z => F (t,z)) = (ball x t).indicator (fun z => g z / t^2) := by
      funext z
      simp only [F, indicator, mem_ball, dist_eq_norm, norm_sub_rev z x]
    rw [he, integral_indicator measurableSet_ball, integral_div]
    rfl
  refine ⟨hi.integral_prod_left.congr (.of_forall hs), ?_⟩
  simp_rw [← hs]
  exact ((integral_prod F hi).symm.trans (integral_prod_symm F hi)).trans
    (integral_congr_ae (hn.mono fun z hz => (hv hz).2))

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Layer_sec

section LO_C0_X_Mixed_sec

open MeasureTheory Set Filter Metric
open scoped Topology
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.X
noncomputable section

private def weightedMean {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (W : A.Sphere → E →L[ℝ] F)
    (h : R3 → E) (y : R3) (t : ℝ) :=
  ∫ ω : A.Sphere, (W ω) (h (y + t • (ω : R3))) ∂unitSphereMeasure

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem space_derivative (W : A.Sphere → E →L[ℝ] F) (hW : Continuous W)
    {h : R3 → E} (hh : ContDiff ℝ 1 h) (t : ℝ) :
    fderiv ℝ (fun z => weightedMean W h z t) =
      fun z => weightedMean (fun ω => ContinuousLinearMap.compL ℝ R3 E F (W ω)) (fderiv ℝ h) z t := by
  funext y
  have ca : Continuous (fun p : R3 × A.Sphere => p.1 + t • (p.2 : R3)) := by fun_prop
  apply (A.hasFDerivAt_compact_integral (μ := unitSphereMeasure)
    (F := fun p : R3 × A.Sphere => W p.2 (h (p.1 + t • (p.2 : R3))))
    (D := fun p => (W p.2).comp (fderiv ℝ h (p.1 + t • (p.2 : R3))))
    isCompact_univ (.of_forall fun _ => mem_univ _)
    ((hW.comp continuous_snd).clm_apply (hh.continuous.comp ca))
    ((hW.comp continuous_snd).clm_comp ((hh.continuous_fderiv one_ne_zero).comp ca)) _ y).fderiv
  intro z ω
  have hd : HasFDerivAt (fun x => h (x + t • (ω : R3))) (fderiv ℝ h (z + t • (ω : R3))) z :=
    (((hh.differentiable one_ne_zero _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (t • (ω : R3)))).congr_of_eventuallyEq
      (.of_forall fun _ => rfl)).congr_fderiv (ContinuousLinearMap.comp_id _)
  exact (W ω).hasFDerivAt.comp z hd

private theorem radius_derivative (W : A.Sphere → E →L[ℝ] F) (hW : Continuous W)
    {h : R3 → E} (hh : ContDiff ℝ 1 h) (y : R3) :
    deriv (weightedMean W h y) =
      weightedMean (fun ω => (W ω).comp (ContinuousLinearMap.apply ℝ E (ω : R3))) (fderiv ℝ h) y := by
  funext t
  let D (p : ℝ × A.Sphere) := (W p.2) (fderiv ℝ h (y + p.1 • (p.2 : R3)) (p.2 : R3))
  have ca : Continuous (fun p : ℝ × A.Sphere => y + p.1 • (p.2 : R3)) := by fun_prop
  have cF := (hW.comp (continuous_snd (X := ℝ))).clm_apply (hh.continuous.comp ca)
  have cD : Continuous D := (hW.comp continuous_snd).clm_apply
    (((hh.continuous_fderiv one_ne_zero).comp ca).clm_apply (continuous_subtype_val.comp continuous_snd))
  obtain ⟨B, hB⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_univ (X := A.Sphere))).exists_bound_of_continuousOn cD.continuousOn
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := unitSphereMeasure)
    (F := fun s (ω : A.Sphere) => (W ω) (h (y + s • (ω : R3)))) (F' := fun s ω => D (s,ω))
    (bound := fun _ => B) (ball_mem_nhds t zero_lt_one) _ _ _ _ (integrable_const _) _).2.deriv
  · exact .of_forall fun s => (cF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact A.sphere_integrable (cF.comp (continuous_const.prodMk continuous_id))
  · exact (cD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact .of_forall fun ω s hs => hB (s,ω) ⟨ball_subset_closedBall hs, mem_univ _⟩
  · refine .of_forall fun ω s _ => (W ω).hasFDerivAt.comp_hasDerivAt s ?_
    apply (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    exact ((((hasDerivAt_id s).smul_const (ω : R3)).const_add y).congr_of_eventuallyEq
      (.of_forall fun _ => rfl)).congr_deriv (one_smul ℝ (ω : R3))

private theorem space_bound (j : ℕ) (W : A.Sphere → E →L[ℝ] F) (hW : Continuous W)
    (hcontract : ∀ ω v, ‖W ω v‖ ≤ ‖v‖) {h : R3 → E} (hh : ContDiff ℝ j h)
    (y : R3) (t B : ℝ) (hb : ∀ ω : A.Sphere, ‖iteratedFDeriv ℝ j h (y + t • (ω : R3))‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun z => weightedMean W h z t) y‖ ≤ B := by
  induction j generalizing E F with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    simp only [norm_iteratedFDeriv_zero] at hb
    simpa only [weightedMean, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := unitSphereMeasure)
        (.of_forall fun ω => (hcontract ω _).trans (hb ω)))
  | succ j ih =>
    have hc : ContDiff ℝ 1 h := hh.of_le (by simp)
    rw [← norm_iteratedFDeriv_fderiv, space_derivative W hW hc t]
    refine ih (fun ω => ContinuousLinearMap.compL ℝ R3 E F (W ω))
      ((ContinuousLinearMap.compL ℝ R3 E F).continuous.comp hW) ?_ (hh.fderiv_right (by simp)) ?_
    · intro ω v
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      exact fun x => (hcontract ω _).trans (v.le_opNorm x)
    · intro ω
      simpa only [norm_iteratedFDeriv_fderiv] using hb ω

private theorem mixed_bound (j l : ℕ) (W : A.Sphere → E →L[ℝ] F) (hW : Continuous W)
    (hcontract : ∀ ω v, ‖W ω v‖ ≤ ‖v‖) {h : R3 → E} (hh : ContDiff ℝ (j+l : ℕ) h)
    (y : R3) (t B : ℝ)
    (hb : ∀ ω : A.Sphere, ‖iteratedFDeriv ℝ (j+l) h (y + t • (ω : R3))‖ ≤ B) :
    mixedNorm (weightedMean W h) j l y t ≤ B := by
  induction l generalizing E F with
  | zero =>
    simpa only [mixedNorm, iteratedDeriv_zero] using space_bound j W hW hcontract hh y t B hb
  | succ l ih =>
    have hc : ContDiff ℝ 1 h := hh.of_le (by exact_mod_cast (show 1 ≤ j+(l+1) by omega))
    unfold mixedNorm
    simp_rw [iteratedDeriv_succ', radius_derivative W hW hc]
    refine ih (fun ω => (W ω).comp (ContinuousLinearMap.apply ℝ E (ω : R3)))
      (hW.clm_comp ((ContinuousLinearMap.apply ℝ E).continuous.comp continuous_subtype_val)) ?_
      (hh.fderiv_right (by simp [add_assoc])) ?_
    · intro ω v
      have hle : ‖v (ω : R3)‖ ≤ ‖v‖ := by
        simpa only [norm_eq_of_mem_sphere, mul_one] using v.le_opNorm (ω : R3)
      exact (hcontract ω _).trans hle
    · intro ω
      rw [norm_iteratedFDeriv_fderiv, Nat.add_assoc]
      exact hb ω

end

theorem sphereMean_hasDerivAt {h : R3 → ℝ} (hh : ContDiff ℝ 1 h) (y : R3) (t : ℝ) :
    HasDerivAt (sphereMean h y)
      (∫ ω : A.Sphere, fderiv ℝ h (y+t • (ω : R3)) (ω : R3) ∂unitSphereMeasure) t := by
  have hc : DifferentiableAt ℝ (sphereMean h y) t :=
    ((sphere_smooth (n := 1) hh).1.comp ((contDiff_const (c := y)).prodMk contDiff_id)).differentiable
      one_ne_zero t
  apply hc.hasDerivAt.congr_deriv
  exact congrFun (radius_derivative (fun _ => ContinuousLinearMap.id ℝ ℝ) continuous_const hh y) t

theorem shifted_decay {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    {y w : R3} {b : ℝ} (hw : ‖w‖ ≤ b) (n : ℕ) (hn : n ≤ 4) :
    ‖iteratedFDeriv ℝ n h (y+w)‖ ≤ A*(1+b)^8/(1+‖y‖)^8 := by
  have hb := (norm_nonneg _).trans hw
  have hy : 1+‖y‖ ≤ (1+b)*(1+‖y+w‖) := by
    have he := norm_sub_le (y+w) w
    rw [add_sub_cancel_right] at he
    nlinarith [mul_nonneg hb (norm_nonneg (y+w))]
  apply (hh.decay_bound n hn _).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy 8) hh.decay_pos.le

theorem sphere_mixed {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) (y : R3)
    {t b : ℝ} (ht : 0 < t) (htb : t ≤ b) (j l : ℕ) (hn : j+l ≤ 4) :
    mixedNorm (sphereMean h) j l y t ≤ A*(1+b)^8/(1+‖y‖)^8 ∧
    mixedNorm (sphereMoment h) j l y t ≤ A*(1+b)^8/(1+‖y‖)^8 := by
  have hb (ω : OneSided.A.Sphere) := shifted_decay (y := y) (w := t • (ω : R3)) hh
    (by simpa [norm_smul, Real.norm_of_nonneg ht.le] using htb) (j+l) hn
  have hc : ContDiff ℝ (j+l : ℕ) h := hh.smooth.of_le (by exact_mod_cast hn)
  exact ⟨mixed_bound j l (fun _ => ContinuousLinearMap.id ℝ ℝ) continuous_const (fun _ _ => le_rfl)
      hc y t _ hb,
    mixed_bound j l (fun ω => (1 : ℝ →L[ℝ] ℝ).smulRight (ω : R3))
      (((ContinuousLinearMap.smulRightL ℝ ℝ R3) 1).continuous.comp continuous_subtype_val)
      (fun ω v => by simp [norm_smul]) hc y t _ hb⟩

theorem radial_envelope (k : ℝ) : IntegrableOn (fun t : ℝ => k/(1+t)^8) (Ioi 0) := by
  have hi := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 8) (by norm_num)).const_mul k
  apply hi.integrableOn.congr_fun _ measurableSet_Ioi
  intro t ht
  have h1 : (0 : ℝ) ≤ 1 + t := by linarith [Set.mem_Ioi.mp ht]
  simp only [Real.norm_of_nonneg (Set.mem_Ioi.mp ht).le, Real.rpow_neg h1, Real.rpow_ofNat, div_eq_mul_inv]

theorem sphere_radial {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) {y : R3}
    {R t : ℝ} (hy : ‖y‖ ≤ R) (ht : 0 < t) (j : ℕ) (hj : j ≤ 4) :
    ‖iteratedFDeriv ℝ j (fun z => sphereMean h z t) y‖ ≤ A*(1+R)^8/(1+t)^8 ∧
    ‖iteratedFDeriv ℝ j (fun z => sphereMoment h z t) y‖ ≤ A*(1+R)^8/(1+t)^8 := by
  have hb (ω : OneSided.A.Sphere) : ‖iteratedFDeriv ℝ j h (y+t • (ω:R3))‖ ≤ A*(1+R)^8/(1+t)^8 := by
    simpa only [add_comm (t • (ω:R3)) y, norm_smul, Real.norm_of_nonneg ht.le, norm_eq_of_mem_sphere, mul_one]
      using shifted_decay (y := t • (ω:R3)) hh hy j hj
  have hc : ContDiff ℝ j h := hh.smooth.of_le (by exact_mod_cast hj)
  exact ⟨space_bound j (fun _ => ContinuousLinearMap.id ℝ ℝ) continuous_const (fun _ _ => le_rfl) hc y t _ hb,
    space_bound j (fun ω => (1 : ℝ →L[ℝ] ℝ).smulRight (ω : R3))
      (((ContinuousLinearMap.smulRightL ℝ ℝ R3) 1).continuous.comp continuous_subtype_val)
      (fun ω v => by simp [norm_smul]) hc y t _ hb⟩

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Mixed_sec

section LO_C0_X_Calculus_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.BlueprintVerify.StoppingRadiusReduction
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

private lemma translated_mean {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    {j : Z → R3} (hj : Measurable j) {h : R3 → ℝ} (hc : Measurable h) (hi : Integrable h volume) :
    Integrates raw.space (fun y => ∫ z, h (y+j z) ∂μ) (μ.real univ * raw.mass h) := by
  let f (p : R3 × Z) := h (p.1 + j p.2)
  have hf : Integrable f (volume.prod μ) := by
    apply (integrable_prod_iff' (hc.comp (measurable_fst.add (hj.comp measurable_snd))).aestronglyMeasurable).mpr
    refine ⟨.of_forall fun z => hi.comp_add_right (j z), ?_⟩
    have he (z : Z) : (∫ y, ‖h (y+j z)‖) = ∫ y, ‖h y‖ :=
      integral_add_right_eq_self (fun y => ‖h y‖) (j z)
    change Integrable (fun z => ∫ y, ‖h (y+j z)‖) μ
    simp_rw [he]
    exact integrable_const _
  refine ⟨hf.integral_prod_left.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [Units.mass, Units.space, integral_smul_measure, integral_smul_measure, integral_integral_swap hf]
  simp_rw [integral_add_right_eq_self h]
  rw [integral_const]
  simp only [smul_eq_mul]
  ring

private theorem spatial_mass {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) (t : ℝ) (ht : 0 ≤ t) :
    Integrates raw.space (fun y => raw.M h y t) (raw.mass h * t^3) ∧
    Integrates raw.space (fun y => sphereMean h y t) (raw.mass h) ∧
    ∀ y, raw.M h y t ∈ Icc 0 (min (C*t^3) (raw.mass h)) := by
  let μ := (volume : Measure R3).restrict (ball (0 : R3) t)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi := density_integrable_volume hh
  have hd : Integrable (raw.dxDensity h) volume := hi.const_mul _
  have hb := translated_mean μ (h := raw.dxDensity h) measurable_id
    (continuous_const.mul hh.smooth.continuous).measurable hd
  have hs := translated_mean unitSphereMeasure (j := fun ω => t • (ω : R3))
    (measurable_subtype_coe.const_smul t) hh.smooth.continuous.measurable hi
  refine ⟨⟨?_, ?_⟩, ?_, fun y => ⟨ballMass_nonneg
    (fun z => mul_nonneg (pow_nonneg c_pos.le 3) (hh.pos z).le) _ _,
    le_min (raw_M_cap_on hh.smooth.continuous y ht (fun z _ => hh.bounded z)) ?_⟩⟩
  · simpa only [Units.M, OneSided.A.ballMass_fixed, id_eq, μ] using hb.1
  · simp_rw [Units.M, OneSided.A.ballMass_fixed]
    apply hb.2.trans
    have herm : μ.real univ = (4/3 : ℝ)*Real.pi*t^3 := by
      have he := ballMass_const 1 (0 : R3) ht
      simpa [μ, ballMass, measureReal_def] using he
    rw [herm]
    have hscalar : raw.mass (raw.dxDensity h) = c^3 * raw.mass h := integral_const_mul _ _
    rw [hscalar, c_cubed]
    field_simp
  · simpa only [sphereMean, probReal_univ, one_mul] using hs
  · rw [raw_mass_eq]
    exact ballMass_le_integral (fun z => mul_nonneg (pow_nonneg c_pos.le 3) (hh.pos z).le) hd _ _

private theorem mean_radius_div {h : R3 → ℝ} (hh : ContDiff ℝ 4 h) (y : R3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sphereMean h y) (OneSided.A.spaceDiv (fun z => sphereMoment h z t) y) t := by
  have hc : ContDiff ℝ 1 (raw.dxDensity h) := contDiff_const.mul (hh.of_le (by norm_num))
  obtain ⟨hmean, hmom⟩ := sphere_smooth (n := 4) hh
  have hd : HasDerivAt (sphereMean h y) (deriv (sphereMean h y) t) t :=
    ((hmean.comp ((contDiff_const (c := y)).prodMk contDiff_id)).differentiable (by norm_num) t).hasDerivAt
  have hdy : DifferentiableAt ℝ (fun z => sphereMoment h z t) y :=
    (hmom.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable (by norm_num) y
  have dv : OneSided.A.spaceDiv (fun z => raw.V h z t) y =
      (3*t^2)*OneSided.A.spaceDiv (fun z => sphereMoment h z t) y := by
    simp_rw [raw_V_eq]
    simpa using OneSided.A.spaceDiv_smul (hasFDerivAt_const (3*t^2) y) hdy
  have hEP := OneSided.A.flux_epd hc y ht
  have dp : HasDerivAt (fun s : ℝ => 3*s^2) (6*t) t :=
    ((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by norm_num; ring)
  have h₁ : HasDerivAt (fun s => raw.P h y s)
      (6*t*sphereMean h y t + (3*t^2)*deriv (sphereMean h y) t) t :=
    (dp.mul hd).congr_of_eventuallyEq (.of_forall fun s => raw_P_eq h y s)
  have he := h₁.unique hEP
  change _ = 2*raw.P h y t/t + OneSided.A.spaceDiv (fun z => raw.V h z t) y at he
  rw [dv, raw_P_eq] at he
  apply hd.congr_deriv
  have ht' : 2 * (3*t^2*sphereMean h y t) / t = 6*t*sphereMean h y t := by field_simp; ring
  rw [ht', add_right_inj] at he
  exact mul_left_cancel₀ (by positivity : 3*t^2 ≠ 0) he

theorem ballSlices_of_continuous {h : R3 → ℝ} (hh : Continuous h) (z : R3) (s : ℝ) :
    BallSlices h z s := by
  have hc : Continuous (fun ω : A.Sphere => h (z + s • (ω : R3))) := by fun_prop
  exact ⟨integrableOn_ball_of_continuous (continuous_const.mul hh) z s,
    A.sphere_integrable hc, A.sphere_integrable (by fun_prop)⟩

theorem l3 : L3Statement := by
  intro h C A hh
  obtain ⟨hf, hv⟩ := sphere_smooth (n := 4) hh.smooth
  have h4 : ContDiff ℝ 4 (raw.dxDensity h) := contDiff_const.mul hh.smooth
  have hc : ContDiff ℝ 1 (raw.dxDensity h) := h4.of_le (by norm_num)
  refine ⟨hf, hv, OneSided.A.ballMass_smooth_pos (n := 4) h4,
    ballSlices_of_continuous hh.smooth.continuous, ?_, ?_, spatial_mass hh, ?_⟩
  · intro y
    simp [sphereMean, sphereMoment, integral_smul, integral_unit_direction, Units.M, ballMass]
  · intro y t ht
    refine ⟨raw_M_deriv hh.smooth.continuous y ht, raw_M_grad (hh.smooth.of_le (by norm_num)) y ht,
      raw_P_eq _ _ _, raw_V_eq _ _ _, raw_V_lt_P hh y ht, OneSided.A.dipole_radius OneSided.A.gauss_ball hc y ht,
      mean_radius_div hh.smooth y ht, ?_⟩
    exact (OneSided.A.flux_epd hc y ht).congr_deriv (add_comm _ _)
  · intro y t b ht htb
    let Λ := A*(1+b)^8 / (1+‖y‖)^8
    have hpoint {w : R3} (hw : ‖w‖ ≤ b) : h (y+w) ≤ Λ :=
      (Real.le_norm_self _).trans (by
        simpa only [norm_iteratedFDeriv_zero] using shifted_decay (y := y) hh hw 0 (by decide))
    have hP : raw.P h y t ≤ 3*t^2*Λ := by
      rw [raw_P_eq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∫ _ : OneSided.A.Sphere, Λ ∂unitSphereMeasure := integral_mono
          (ballSlices_of_continuous hh.smooth.continuous y t).2.1 (integrable_const _) fun ω =>
            hpoint (by simpa only [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht.le] using htb)
        _ = _ := by simp
    refine ⟨?_, hP, (raw_V_lt_P hh y ht).le.trans hP, fun j l hn => sphere_mixed hh y ht htb j l hn⟩
    rw [mul_comm]
    apply raw_M_cap_on hh.smooth.continuous y ht.le
    intro z hz
    have hw : ‖z-y‖ ≤ b := (show ‖z-y‖ < t by simpa only [mem_ball, dist_eq_norm] using hz).le.trans htb
    simpa only [add_sub_cancel] using hpoint hw

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Calculus_sec

section LO_C0_X_Primitive_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient
open LiebOxford.Blueprint.OneSided
open LiebOxford.BlueprintVerify.StoppingRadiusReduction
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)
open ContinuousLinearMap (inl inr)

/-- Integrating over a fixed compact interval preserves parameter derivatives. -/
private theorem interval_smooth {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) {f : X × ℝ → F} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => ∫ s in Ioc (0 : ℝ) 1, f (x,s)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hm : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1 := (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => ⟨hs.1.le,hs.2⟩
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    have hc := continuous_parametric_integral_of_continuous (μ := μ) (f := fun x s => f (x,s))
      hf.continuous (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    simpa only [Measure.restrict_eq_self_of_ae_mem hm] using hc
  | succ n ih =>
    let D (p : X × ℝ) := (fderiv ℝ f p).comp (inl ℝ X ℝ)
    have hD : ContDiff ℝ n D := (hf.fderiv_right (m := (n : ℕ)) (by simp)).clm_comp contDiff_const
    have hd (x : X) := A.hasFDerivAt_compact_integral (μ := μ) (F := f) (D := D)
      isCompact_Icc hm hf.continuous hD.continuous
      (fun z s => ((hf.differentiable (by simp) _).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z s))) x
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    change ContDiff ℝ n (fderiv ℝ (fun x => ∫ s, f (x,s) ∂μ))
    rw [funext (fun x => (hd x).fderiv)]
    exact ih hD

def primitive {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : R3 × ℝ → F) (p : R3 × ℝ) :=
  ∫ t in (0 : ℝ)..p.2, f (p.1,t)

theorem primitive_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {f : R3 × ℝ → F} (hf : ContDiff ℝ n f) : ContDiff ℝ n (primitive f) := by
  have h : ContDiff ℝ n (fun p : (R3 × ℝ) × ℝ => f (p.1.1,p.2*p.1.2)) := hf.comp (by fun_prop)
  have h' := contDiff_snd.smul (interval_smooth n h)
  convert h' using 1
  funext p
  change (∫ t in (0:ℝ)..p.2, f (p.1,t)) = p.2 • ∫ s in Ioc (0:ℝ) 1, f (p.1,s*p.2)
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simpa only [zero_mul, one_mul] using (intervalIntegral.smul_integral_comp_mul_right
    (a := 0) (b := 1) (fun t => f (p.1,t)) p.2).symm

theorem joint_derivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 × ℝ → F} {L : R3 →L[ℝ] F} {v : F} {y : R3} {t : ℝ} (hf : DifferentiableAt ℝ f (y,t))
    (hy : HasFDerivAt (fun z => f (z,t)) L y) (ht : HasDerivAt (fun s => f (y,s)) v t) :
    HasFDerivAt f (L.coprod ((1 : ℝ →L[ℝ] ℝ).smulRight v)) (y,t) := by
  let D := fderiv ℝ f (y,t)
  have hL : D.comp (inl ℝ R3 ℝ) = L := (hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t)).unique hy
  have hR : D.comp (inr ℝ R3 ℝ) = (1 : ℝ →L[ℝ] ℝ).smulRight v :=
    (hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_right y t)).unique ht.hasFDerivAt
  apply hf.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  change D p = _
  have he : p = (inl ℝ R3 ℝ) p.1 + (inr ℝ R3 ℝ) p.2 := by simp
  conv_lhs => rw [he, map_add]
  change (D.comp (inl ℝ R3 ℝ)) p.1 + (D.comp (inr ℝ R3 ℝ)) p.2 = _
  rw [hL, hR]
  rfl

theorem primitive_derivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : R3 × ℝ → F} (hf : ContDiff ℝ 1 f) (y : R3) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (primitive f)
      ((∫ s in Ioo 0 t, fderiv ℝ (fun z => f (z,s)) y).coprod ((1 : ℝ →L[ℝ] ℝ).smulRight (f (y,t)))) (y,t) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  let D (p : R3 × ℝ) := (fderiv ℝ f p).comp (inl ℝ R3 ℝ)
  have hD : Continuous D := (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have dh (z : R3) (s : ℝ) : HasFDerivAt (fun x => f (x,s)) (D (z,s)) z :=
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z s)
  have hμ : ∀ᵐ s ∂μ, s ∈ Icc 0 t := (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => ⟨hs.1.le,hs.2.le⟩
  apply joint_derivative ((primitive_smooth (n := 1) hf).differentiable one_ne_zero _)
  · simp only [primitive, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
      (dh _ _).fderiv]
    exact A.hasFDerivAt_compact_integral (μ := μ) isCompact_Icc hμ hf.continuous hD dh y
  · exact ((hf.continuous.comp (continuous_const.prodMk continuous_id)).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- The regular extension of the mass divided by the squared radius at radius zero. -/
def massKernel (h : R3 → ℝ) (p : R3 × ℝ) :=
  p.2 * ∫ z in ball (0 : R3) 1, raw.dxDensity h (p.1+p.2 • z)

theorem massKernel_pos_eq (h : R3 → ℝ) (y : R3) {t : ℝ} (ht : 0 < t) :
    massKernel h (y,t) = raw.M h y t/t^2 := by
  rw [Units.M, A.ballMass_unit _ _ ht]
  unfold massKernel
  dsimp only
  field_simp

theorem massKernel_smooth {h : R3 → ℝ} (hh : ContDiff ℝ 4 h) : ContDiff ℝ 4 (massKernel h) := by
  let μ := (volume : Measure R3).restrict (ball (0:R3) 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hμ : ∀ᵐ z ∂μ, z ∈ closedBall (0:R3) 1 :=
    (ae_restrict_mem measurableSet_ball).mono fun _ hz => ball_subset_closedBall hz
  have hc : ContDiff ℝ 4 (raw.dxDensity h) := contDiff_const.mul hh
  have hf : ContDiff ℝ 4 (fun p : (R3 × ℝ) × R3 => raw.dxDensity h (p.1.1+p.1.2 • p.2)) := hc.comp (by fun_prop)
  exact contDiff_snd.mul (A.contDiff_compact_integral 4 (isCompact_closedBall _ _) hμ continuous_id hf)

theorem massKernel_gradient {h : R3 → ℝ} (hh : ContDiff ℝ 1 h) (y : R3) {t : ℝ} (ht : 0 < t) :
    HasGradientAt (fun z => massKernel h (z,t)) ((3 : ℝ) • sphereMoment h y t) y := by
  have hd := (raw_M_grad hh y ht).hasFDerivAt.mul_const (t^2)⁻¹
  simp_rw [funext (fun z => massKernel_pos_eq h z ht), div_eq_mul_inv]
  apply hd.congr_fderiv
  ext v
  simp [raw_V_eq, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  field_simp

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Primitive_sec
