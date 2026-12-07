import LO1486_Defs
import LO1486_A_Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Site Potential Calculus and Gradient Decay

Regularity, gradient formula, spherical cap estimates, and `L²` gradient bounds for the
cutoff site potential `sitePot h L.f x y`.
-/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Gradient
open LiebOxford.BlueprintVerify.StoppingRadiusReduction (ballMass ballMass_nonneg)

namespace LiebOxford.Blueprint.OneSided.S

noncomputable section

lemma cutoffLaw_zero (L : CutoffLaw) {u : ℝ} (hu : u < L.δ ∨ 1 - L.δ < u) :
    L.f u = 0 := by
  by_contra h
  have hm := L.support_sub (show u ∈ Function.support L.f from h)
  rcases hu with hlt | hgt
  · exact (not_lt_of_ge hm.1) hlt
  · exact (not_lt_of_ge hm.2) hgt

lemma primF_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (v : ℝ) :
    HasDerivAt (primF f) (f v) v :=
  (hf.integral_hasStrictDerivAt 0 v).hasDerivAt

lemma primF_contDiff (L : CutoffLaw) : ContDiff ℝ 2 (primF L.f) := by
  have hd := primF_hasDerivAt L.smooth.continuous
  have he : deriv (primF L.f) = L.f := funext fun u => (hd u).deriv
  have hf : ContDiff ℝ 1 L.f := L.smooth.of_le (by norm_num)
  exact (contDiff_succ_iff_deriv (n := 1)).2
    ⟨fun u => (hd u).differentiableAt, by simp [he, hf]⟩

lemma primF_eq_zero_of_lt_cutoff (L : CutoffLaw) {v : ℝ} (hv : 0 ≤ v) (hδ : v < L.δ) :
    primF L.f v = 0 := by
  rw [primF, intervalIntegral.integral_of_le hv]
  calc
    (∫ u in Ioc 0 v, L.f u) = ∫ _ in Ioc 0 v, (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      exact cutoffLaw_zero L (Or.inl (hu.2.trans_lt hδ))
    _ = 0 := integral_zero _ _

lemma primF_mem_Icc (L : CutoffLaw) {v : ℝ} (hv : 0 ≤ v) : primF L.f v ∈ Icc 0 1 := by
  refine ⟨intervalIntegral.integral_nonneg hv (fun u _ => L.nonneg u), ?_⟩
  by_cases h : v ≤ 1
  · exact (intervalIntegral.integral_mono_interval le_rfl hv h
      (ae_of_all _ L.nonneg) (L.smooth.continuous.intervalIntegrable 0 1)).trans L.mass_le_one
  · have h1v : 1 ≤ v := (lt_of_not_ge h).le
    have hz : ∫ u in (1 : ℝ)..v, L.f u = 0 := by
      rw [intervalIntegral.integral_of_le h1v]
      calc
        (∫ u in Ioc 1 v, L.f u) = ∫ _ in Ioc 1 v, (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro u hu
          exact cutoffLaw_zero L (Or.inr (by linarith [L.δ_pos, hu.1]))
        _ = 0 := integral_zero _ _
    unfold primF
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (L.smooth.continuous.intervalIntegrable 0 1) (L.smooth.continuous.intervalIntegrable 1 v),
      hz, add_zero]
    exact L.mass_le_one

lemma hasFDerivAt_norm_of_ne {z : R3} (hz : z ≠ 0) :
    HasFDerivAt (fun y : R3 => ‖y‖) (innerSL ℝ (‖z‖⁻¹ • z)) z := by
  have hz' := norm_pos_iff.mpr hz
  have hs := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hz'.ne')).comp_hasFDerivAt z
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have he : (fun y : R3 => √(‖y‖ ^ 2)) = fun y => ‖y‖ := by
    ext y
    exact Real.sqrt_sq (norm_nonneg y)
  change HasFDerivAt (fun y : R3 => √(‖y‖ ^ 2)) _ z at hs
  rw [he] at hs
  refine hs.congr_fderiv ?_
  ext v
  simp only [Real.sqrt_sq (norm_nonneg z), smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_smul_left]
  field_simp [hz'.ne']
  rw [two_smul, two_mul]

lemma hasFDerivAt_siteRadius {x y : R3} (hxy : x ≠ y) :
    HasFDerivAt (fun z : R3 => ‖x - z‖) (innerSL ℝ (‖x - y‖⁻¹ • (y - x))) y := by
  have h := (hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hxy.symm)).comp y
    ((hasFDerivAt_id y).sub_const x)
  have he : (fun z : R3 => ‖z - x‖) = fun z => ‖x - z‖ :=
    funext fun z => norm_sub_rev z x
  simpa only [Function.comp_def, id_eq, comp_id, he, norm_sub_rev y x] using h

lemma continuous_siteGradient {w : R3 × R3 → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (fun p : R3 × R3 => ∇ (fun y => w (p.1, y)) p.2) := by
  have he (p : R3 × R3) :
      fderiv ℝ (fun y => w (p.1, y)) p.2 =
        (fderiv ℝ w p).comp (ContinuousLinearMap.inr ℝ R3 R3) := by
    have hd := (hw.differentiable (by norm_num) p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    exact hd.fderiv
  simp_rw [gradient, he]
  exact (InnerProductSpace.toDual ℝ R3).symm.continuous.comp
    ((hw.continuous_fderiv (by norm_num)).clm_comp continuous_const)

lemma integrable_siteGradient_bound : Integrable (fun y : R3 => ((1 + ‖y‖) ^ 4)⁻¹) volume := by
  have hi := integrable_one_add_norm (E := R3) (μ := volume) (r := 4) (by norm_num)
  have he : (fun y : R3 => (1 + ‖y‖) ^ (-(4 : ℝ))) = fun y => ((1 + ‖y‖) ^ 4)⁻¹ := by
    funext y
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
  rwa [he] at hi

end

end LiebOxford.Blueprint.OneSided.S
