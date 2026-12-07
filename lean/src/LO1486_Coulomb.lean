import LO1486_Statement
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral

/-!
# Three-Dimensional Coulomb Kernel, Positive Definiteness, Newton Shell/Ball Formulas, and `N`-Body Marginals

Establishes the Gaussian self-convolution representation and positive definiteness of the
three-dimensional Coulomb kernel, Onsager's bilinear inequality, `L¹ ∩ L^{4/3}` Coulomb
integrability, polar and cylindrical integration formulas on `ℝ³`, Newton's shell and solid-ball
potential theorems, and basic `NBodyState` marginal properties.
-/

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology Pointwise

namespace LiebOxford

/-- Two-dimensional Euclidean space `ℝ²` (used for cylindrical and slice reductions). -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Coulomb Kernel and Gaussian Integral Representation -/

/-- The 3D Coulomb kernel `|x - y|⁻¹`, which vanishes on the diagonal `x = y` via `(0 : ℝ)⁻¹ = 0`. -/
noncomputable def coulombKernel (x y : R3) : ℝ := ‖x - y‖⁻¹

theorem coulombKernel_measurable : Measurable (fun p : R3 × R3 => coulombKernel p.1 p.2) :=
  (continuous_fst.sub continuous_snd).norm.measurable.inv

/-- Gaussian integral representation of `r⁻¹` for `r > 0`:
`r⁻¹ = (2 / √π) * ∫_{s > 0} exp(-(s² r²)) ds`. -/
theorem inv_eq_gaussian_integral {r : ℝ} (hr : 0 < r) :
    r⁻¹ = (2 / Real.sqrt Real.pi) * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s ^ 2 * r ^ 2)) := by
  have hcongr : (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s ^ 2 * r ^ 2))) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 2) * s ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    ring_nf
  rw [hcongr, integral_gaussian_Ioi (r ^ 2), Real.sqrt_div Real.pi_pos.le,
    Real.sqrt_sq hr.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hr.ne', hpi]

/-- Extended-real (`lintegral`) version of the Gaussian representation of `r⁻¹` for `r > 0`. -/
theorem lintegral_gaussian_Ioi_eq {r : ℝ} (hr : 0 < r) :
    (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s ^ 2 * r ^ 2)))) =
      ENNReal.ofReal (Real.sqrt Real.pi / (2 * r)) := by
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2 * r ^ 2))) (Set.Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun s : ℝ => Real.exp (-(r ^ 2) * s ^ 2)) (Set.Ioi (0 : ℝ)) volume := by
      rw [integrableOn_Ioi_exp_neg_mul_sq_iff]
      positivity
    refine h1.congr_fun (fun s _ => ?_) measurableSet_Ioi
    ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun s => Real.exp_nonneg _)]
  have hval := inv_eq_gaussian_integral hr
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsol : (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s ^ 2 * r ^ 2))) =
      Real.sqrt Real.pi / (2 * r) := by
    have h2 : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / (2 * r)) = r⁻¹ := by
      field_simp [hr.ne', hpi.ne']
    have hne : (2 : ℝ) / Real.sqrt Real.pi ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (hval.symm.trans h2.symm)
  rw [hsol]

/-- Product of two sigma-finite measures where the second is atomless assigns zero mass to the diagonal. -/
theorem measure_prod_diagonal_zero {μ ν : Measure R3} [SigmaFinite μ] [SigmaFinite ν] [NullSingletonClass ν] :
    (μ.prod ν) {p : R3 × R3 | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : R3 × R3 | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply hmeas]
  simp only [Set.preimage, Set.mem_ofPred_eq]
  have hzero : ∀ x : R3, ν {y : R3 | x = y} = 0 := by
    intro x
    have heq : {y : R3 | x = y} = {x} := by ext y; simp [eq_comm]
    rw [heq, measure_singleton]
  simp_rw [hzero]
  simp

theorem ae_ne_of_prod_noAtoms {μ ν : Measure R3} [SigmaFinite μ] [SigmaFinite ν] [NullSingletonClass ν] :
    ∀ᵐ p : R3 × R3 ∂(μ.prod ν), p.1 ≠ p.2 := by
  rw [ae_iff]
  simpa [Classical.not_not] using measure_prod_diagonal_zero (μ := μ) (ν := ν)

/-! ### 3D Gaussian Self-Convolution and Positive Definiteness of Coulomb Energy -/

/-- Integrability of `u ↦ exp(-(b * ‖u‖²))` on `ℝ³` for `b > 0`. -/
theorem integrable_gaussian_R3 {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : R3 => Real.exp (-(b * ‖u‖ ^ 2))) volume := by
  let g : ℝ → ℝ := fun r => Real.exp (-(b * r ^ 2))
  change Integrable (fun u : R3 => g ‖u‖) volume
  rw [MeasureTheory.integrable_fun_norm_addHaar]
  have hdim : Module.finrank ℝ R3 - 1 = 2 := by simp
  rw [hdim]
  have h1 := integrableOn_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  refine h1.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp [g, smul_eq_mul, neg_mul]

/-- Normalization constant `∫_{u ∈ ℝ³} exp(-4 s² ‖u‖²) du` for the 3D Gaussian self-convolution. -/
noncomputable def gaussNormConst (s : ℝ) : ℝ :=
  ∫ u : R3, Real.exp (-(4 * s ^ 2 * ‖u‖ ^ 2))

theorem gaussNormConst_pos {s : ℝ} (hs : 0 < s) : 0 < gaussNormConst s := by
  unfold gaussNormConst
  have hb : 0 < 4 * s ^ 2 := by positivity
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) (integrable_gaussian_R3 hb)]
  have hsupp : Function.support (fun u : R3 => Real.exp (-(4 * s ^ 2 * ‖u‖ ^ 2))) = Set.univ := by
    ext u; simp [(Real.exp_pos _).ne']
  rw [hsupp]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : R3) zero_lt_one)
    (measure_mono (Set.subset_univ _))

/-- Pointwise parallelogram factorization of the Gaussian product:
`exp(-2 s² ‖x - z‖²) * exp(-2 s² ‖y - z‖²) = exp(-s² ‖x - y‖²) * exp(-4 s² ‖z - (1/2)(x + y)‖²)`. -/
theorem gaussian_prod_eq_midpoint (s : ℝ) (x y z : R3) :
    Real.exp (-(2 * s ^ 2 * ‖x - z‖ ^ 2)) * Real.exp (-(2 * s ^ 2 * ‖y - z‖ ^ 2)) =
      Real.exp (-(s ^ 2 * ‖x - y‖ ^ 2)) *
        Real.exp (-(4 * s ^ 2 * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp_rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- Real-space self-convolution identity for the 3D Gaussian kernel (`s > 0`):
`exp(-s² ‖x - y‖²) = (gaussNormConst s)⁻¹ * ∫ z, exp(-2 s² ‖x - z‖²) * exp(-2 s² ‖y - z‖²)`. -/
theorem exp_neg_mul_sq_norm_sub_eq_conv {s : ℝ} (hs : 0 < s) (x y : R3) :
    Real.exp (-(s ^ 2 * ‖x - y‖ ^ 2)) =
      (gaussNormConst s)⁻¹ *
        ∫ z : R3, Real.exp (-(2 * s ^ 2 * ‖x - z‖ ^ 2)) * Real.exp (-(2 * s ^ 2 * ‖y - z‖ ^ 2)) := by
  have hconv : (∫ z : R3, Real.exp (-(2 * s ^ 2 * ‖x - z‖ ^ 2)) * Real.exp (-(2 * s ^ 2 * ‖y - z‖ ^ 2))) =
      Real.exp (-(s ^ 2 * ‖x - y‖ ^ 2)) * gaussNormConst s := by
    simp_rw [gaussian_prod_eq_midpoint s x y]
    rw [integral_const_mul,
      integral_sub_right_eq_self
        (fun u : R3 => Real.exp (-(4 * s ^ 2 * ‖u‖ ^ 2))) ((1 / 2 : ℝ) • (x + y))]
    rfl
  have hc : gaussNormConst s ≠ 0 := (gaussNormConst_pos hs).ne'
  exact eq_inv_mul_iff_mul_eq₀ hc |>.mpr (by linarith [hconv])

/-- Bilinear Gaussian self-convolution identity for `L¹(ℝ³)` functions `f, g`. -/
theorem fun_gaussian_bilinear {s : ℝ} (hs : 0 < s)
    {f g : R3 → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ p : R3 × R3, f p.1 * g p.2 * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))) =
      (gaussNormConst s)⁻¹ *
        ∫ z : R3,
          (∫ x : R3, f x * Real.exp (-(2 * s ^ 2 * ‖x - z‖ ^ 2))) *
          (∫ y : R3, g y * Real.exp (-(2 * s ^ 2 * ‖y - z‖ ^ 2))) := by
  let F : (R3 × R3) × R3 → ℝ := fun q =>
    f q.1.1 * g q.1.2 *
      (Real.exp (-(2 * s ^ 2 * ‖q.1.1 - q.2‖ ^ 2)) * Real.exp (-(2 * s ^ 2 * ‖q.1.2 - q.2‖ ^ 2)))
  have hker_cont : Continuous (fun q : (R3 × R3) × R3 =>
      Real.exp (-(2 * s ^ 2 * ‖q.1.1 - q.2‖ ^ 2)) * Real.exp (-(2 * s ^ 2 * ‖q.1.2 - q.2‖ ^ 2))) := by
    fun_prop
  have hF_meas : AEStronglyMeasurable F ((volume.prod volume).prod volume) :=
    ((hf.mul_prod hg).aestronglyMeasurable.comp_fst).mul hker_cont.aestronglyMeasurable
  have hF_int : Integrable F ((volume.prod volume).prod volume) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨ae_of_all _ fun p => ?_, ?_⟩
    · have hg_z := (integrable_gaussian_R3 (b := 4 * s ^ 2) (by positivity)).comp_sub_right
        ((1 / 2 : ℝ) • (p.1 + p.2))
      refine (hg_z.const_mul (f p.1 * g p.2 * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)))).congr
        (ae_of_all _ fun z => ?_)
      dsimp [F]
      rw [gaussian_prod_eq_midpoint s p.1 p.2 z]
      ring
    · refine ((hf.norm.mul_prod hg.norm).mul_const (gaussNormConst s)).mono'
        (hF_meas.norm.integral_prod_right') (ae_of_all _ fun p => ?_)
      have hnorm_z : ∀ z : R3, ‖F (p, z)‖ =
          (‖f p.1‖ * ‖g p.2‖ * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))) *
            Real.exp (-(4 * s ^ 2 * ‖z - (1 / 2 : ℝ) • (p.1 + p.2)‖ ^ 2)) := by
        intro z
        change ‖f p.1 * g p.2 *
          (Real.exp (-(2 * s ^ 2 * ‖p.1 - z‖ ^ 2)) * Real.exp (-(2 * s ^ 2 * ‖p.2 - z‖ ^ 2)))‖ = _
        rw [norm_mul (f p.1 * g p.2), norm_mul (f p.1) (g p.2),
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
          gaussian_prod_eq_midpoint s p.1 p.2 z]
        ring
      simp_rw [hnorm_z]
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun u : R3 => Real.exp (-(4 * s ^ 2 * ‖u‖ ^ 2)))
          ((1 / 2 : ℝ) • (p.1 + p.2)),
        show (∫ x : R3, Real.exp (-(4 * s ^ 2 * ‖x‖ ^ 2))) = gaussNormConst s from rfl,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussNormConst_pos hs).le)]
      apply mul_le_mul_of_nonneg_right _ (gaussNormConst_pos hs).le
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s, sq_nonneg ‖p.1 - p.2‖]))
  calc
    (∫ p : R3 × R3, f p.1 * g p.2 * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)))
      = ∫ p : R3 × R3, ((gaussNormConst s)⁻¹ * ∫ z : R3, F (p, z)) ∂(volume.prod volume) := by
        change (∫ p : R3 × R3, _ ∂(volume.prod volume)) = _
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only
        rw [exp_neg_mul_sq_norm_sub_eq_conv hs p.1 p.2]
        dsimp [F]
        rw [show f p.1 * g p.2 * ((gaussNormConst s)⁻¹ *
            ∫ z : R3, Real.exp (-(2 * s ^ 2 * ‖p.1 - z‖ ^ 2)) * Real.exp (-(2 * s ^ 2 * ‖p.2 - z‖ ^ 2))) =
            (gaussNormConst s)⁻¹ * ((f p.1 * g p.2) *
            ∫ z : R3, Real.exp (-(2 * s ^ 2 * ‖p.1 - z‖ ^ 2)) * Real.exp (-(2 * s ^ 2 * ‖p.2 - z‖ ^ 2))) by ring,
          ← integral_const_mul]
    _ = (gaussNormConst s)⁻¹ * ∫ p : R3 × R3, (∫ z : R3, F (p, z)) ∂(volume.prod volume) :=
        integral_const_mul _ _
    _ = (gaussNormConst s)⁻¹ * ∫ z : R3, (∫ p : R3 × R3, F (p, z) ∂(volume.prod volume)) := by
        rw [MeasureTheory.integral_integral_swap hF_int]
    _ = _ := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only
        have hrew : (fun p : R3 × R3 => F (p, z)) =
            fun p : R3 × R3 =>
              (f p.1 * Real.exp (-(2 * s ^ 2 * ‖p.1 - z‖ ^ 2))) *
              (g p.2 * Real.exp (-(2 * s ^ 2 * ‖p.2 - z‖ ^ 2))) := by
          ext p; dsimp [F]; ring
        rw [hrew]
        convert MeasureTheory.integral_prod_mul (μ := volume) (ν := volume)
          (fun x : R3 => f x * Real.exp (-(2 * s ^ 2 * ‖x - z‖ ^ 2)))
          (fun y : R3 => g y * Real.exp (-(2 * s ^ 2 * ‖y - z‖ ^ 2)))

/-- Positive definiteness of the 3D Gaussian kernel `exp(-s² ‖x - y‖²)` on `L¹(ℝ³)`. -/
theorem gaussianKernel_posDef {s : ℝ} (hs : 0 < s) {f : R3 → ℝ} (hf : Integrable f volume) :
    0 ≤ ∫ p : R3 × R3, f p.1 * f p.2 * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)) := by
  rw [fun_gaussian_bilinear hs hf hf]
  apply mul_nonneg (inv_nonneg.mpr (gaussNormConst_pos hs).le)
  apply integral_nonneg
  intro z
  exact mul_self_nonneg _

/-- Bilinear Coulomb pairing `(1/2) ∫_{ℝ³ × ℝ³} f(x) g(y) |x - y|⁻¹ dx dy`. -/
noncomputable def DirectCoulombBilinear (f g : R3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ p : R3 × R3, f p.1 * g p.2 * ‖p.1 - p.2‖⁻¹ ∂(volume.prod volume)

/-- Integrability class for functions `f ∈ L¹(ℝ³)` with finite Coulomb self-energy. -/
def CoulombIntegrable (f : R3 → ℝ) : Prop :=
  Integrable f volume ∧
  Integrable (fun p : R3 × R3 => f p.1 * f p.2 * ‖p.1 - p.2‖⁻¹) (volume.prod volume)

theorem DirectCoulomb_eq_bilinear {ρ : R3 → ℝ} (hρ : CoulombIntegrable ρ) :
    DirectCoulomb ρ = DirectCoulombBilinear ρ ρ := by
  unfold DirectCoulomb DirectCoulombBilinear
  rw [← MeasureTheory.integral_prod _ hρ.2]

/-- Positive definiteness of the Coulomb kernel on `L¹(ℝ³)` functions with integrable Coulomb energy. -/
theorem coulombKernel_posDef {f : R3 → ℝ} (hf : CoulombIntegrable f) :
    0 ≤ ∫ p : R3 × R3, f p.1 * f p.2 * ‖p.1 - p.2‖⁻¹ ∂(volume.prod volume) := by
  let H : (R3 × R3) → ℝ → ℝ := fun p s =>
    f p.1 * f p.2 * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))
  let μs : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) ((volume.prod volume).prod μs) := by
    have hff : AEStronglyMeasurable (fun q : (R3 × R3) × ℝ => f q.1.1 * f q.1.2)
        ((volume.prod volume).prod μs) := (hf.1.mul_prod hf.1).aestronglyMeasurable.comp_fst
    have hexp : Continuous (fun q : (R3 × R3) × ℝ =>
        Real.exp (-(q.2 ^ 2 * ‖q.1.1 - q.1.2‖ ^ 2))) := by fun_prop
    exact hff.mul hexp.aestronglyMeasurable
  have hH_int : Integrable (Function.uncurry H) ((volume.prod volume).prod μs) := by
    refine ⟨hH_meas, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hH_meas.norm.aemeasurable.ennreal_ofReal]
    have hae : (∫⁻ p : R3 × R3, (∫⁻ s, ENNReal.ofReal ‖H p s‖ ∂μs) ∂(volume.prod volume)) =
        ∫⁻ p : R3 × R3, ENNReal.ofReal (Real.sqrt Real.pi / 2) *
          ENNReal.ofReal ‖f p.1 * f p.2 * ‖p.1 - p.2‖⁻¹‖ ∂(volume.prod volume) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_ne_of_prod_noAtoms (μ := volume) (ν := volume)] with p hp
      have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      have hnorm : ∀ s : ℝ, ENNReal.ofReal ‖H p s‖ =
          ENNReal.ofReal (|f p.1 * f p.2|) *
            ENNReal.ofReal (Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))) := by
        intro s
        change ENNReal.ofReal |f p.1 * f p.2 * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))| = _
        rw [abs_mul, abs_of_pos (Real.exp_pos _), ENNReal.ofReal_mul (abs_nonneg _)]
      simp_rw [hnorm]
      rw [lintegral_const_mul _ (by measurability)]
      dsimp [μs]
      rw [lintegral_gaussian_Ioi_eq hr, ← ENNReal.ofReal_mul (abs_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [abs_mul (f p.1 * f p.2), abs_of_pos (inv_pos.mpr hr)]
      field_simp [hr.ne']
    dsimp only [Function.uncurry]
    rw [hae, lintegral_const_mul'' _ hf.2.aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [← hasFiniteIntegral_iff_norm]
    exact hf.2.hasFiniteIntegral
  have hswap := MeasureTheory.integral_integral_swap hH_int
  have hnonneg_s : 0 ≤ ∫ s, (∫ p : R3 × R3, H p s ∂(volume.prod volume)) ∂μs := by
    refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
    exact gaussianKernel_posDef hs hf.1
  have hlhs : (2 / Real.sqrt Real.pi) * (∫ p : R3 × R3, (∫ s, H p s ∂μs) ∂(volume.prod volume)) =
      ∫ p : R3 × R3, f p.1 * f p.2 * ‖p.1 - p.2‖⁻¹ ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_of_prod_noAtoms (μ := volume) (ν := volume)] with p hp
    have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    dsimp [H, μs]
    rw [integral_const_mul, mul_left_comm, ← inv_eq_gaussian_integral hr]
  rw [← hlhs, hswap]
  exact mul_nonneg (by positivity) hnonneg_s

theorem coulombKernel_posDef_iterated {f : R3 → ℝ} (hf : CoulombIntegrable f) :
    0 ≤ ∫ x : R3, ∫ y : R3, f x * f y * ‖x - y‖⁻¹ := by
  rw [← MeasureTheory.integral_prod _ hf.2]
  exact coulombKernel_posDef hf

theorem DirectCoulomb_nonneg {f : R3 → ℝ} (hf : CoulombIntegrable f) :
    0 ≤ DirectCoulomb f := by
  unfold DirectCoulomb
  exact mul_nonneg (by norm_num) (coulombKernel_posDef_iterated hf)

/-- Any density measure `volume.withDensity w` is atomless. -/
theorem noAtoms_withDensity_volume (w : R3 → ℝ≥0∞) :
    NullSingletonClass (volume.withDensity w) := by
  refine ⟨fun x => ?_⟩
  simp [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton]

/-- Cross-integrability of `f(x) g(y) |x - y|⁻¹` for `f, g ∈ CoulombIntegrable`. -/
theorem coulomb_cross_integrable {f g : R3 → ℝ}
    (hf : CoulombIntegrable f) (hg : CoulombIntegrable g) :
    Integrable (fun p : R3 × R3 => f p.1 * g p.2 * ‖p.1 - p.2‖⁻¹) (volume.prod volume) := by
  have hgauss_term (u v : R3 → ℝ) (hu : Integrable u volume) (hv : Integrable v volume) (s : ℝ) :
      Integrable (fun p : R3 × R3 => u p.1 * v p.2 * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)))
        (volume.prod volume) := by
    refine (hu.norm.mul_prod hv.norm).mono'
      ((hu.mul_prod hv).aestronglyMeasurable.mul (by fun_prop))
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s, sq_nonneg ‖p.1 - p.2‖]))
  have habs_le : ∀ {s : ℝ}, 0 < s →
      2 * (∫ p : R3 × R3, |f p.1| * |g p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))) ≤
        (∫ p : R3 × R3, |f p.1| * |f p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))) +
        (∫ p : R3 × R3, |g p.1| * |g p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))) := by
    intro s hs
    have hsub_int : Integrable (fun x : R3 => |f x| - |g x|) volume :=
      (hf.1.abs.sub hg.1.abs).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply])
    have hpd0 := gaussianKernel_posDef hs hsub_int
    have hvol_eq : (volume : Measure (R3 × R3)) = volume.prod volume := rfl
    rw [hvol_eq] at hpd0
    have hpd : 0 ≤ ∫ p : R3 × R3,
        (|f p.1| - |g p.1|) * (|f p.2| - |g p.2|) * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))
        ∂(volume.prod volume) := by
      rw [← integral_congr_ae (ae_of_all _ fun _ => rfl)]
      exact hpd0
    have hff := hgauss_term (fun x => |f x|) (fun x => |f x|) hf.1.abs hf.1.abs s
    have hgg := hgauss_term (fun x => |g x|) (fun x => |g x|) hg.1.abs hg.1.abs s
    have hfg := hgauss_term (fun x => |f x|) (fun x => |g x|) hf.1.abs hg.1.abs s
    have hgf := hgauss_term (fun x => |g x|) (fun x => |f x|) hg.1.abs hf.1.abs s
    have hrew : (fun p : R3 × R3 =>
        (|f p.1| - |g p.1|) * (|f p.2| - |g p.2|) * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))) =
        fun p : R3 × R3 =>
          (|f p.1| * |f p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)) +
           |g p.1| * |g p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))) -
          (|f p.1| * |g p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)) +
           |g p.1| * |f p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))) := by
      ext p; ring
    have hsub_eq := integral_sub (hff.add hgg) (hfg.add hgf)
    have hadd1 := integral_add hff hgg
    have hadd2 := integral_add hfg hgf
    dsimp only [Pi.add_apply] at hsub_eq
    rw [hrew, hsub_eq, hadd1, hadd2] at hpd
    have hsymm : (∫ p : R3 × R3, |g p.1| * |f p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)) ∂(volume.prod volume)) =
        ∫ p : R3 × R3, |f p.1| * |g p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)) ∂(volume.prod volume) := by
      rw [MeasureTheory.integral_prod _ hgf, MeasureTheory.integral_prod _ hfg,
        MeasureTheory.integral_integral_swap hgf]
      refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => ?_))
      dsimp only
      rw [norm_sub_rev]; ring
    change 2 * (∫ p : R3 × R3, _ ∂(volume.prod volume)) ≤
      (∫ p : R3 × R3, _ ∂(volume.prod volume)) + (∫ p : R3 × R3, _ ∂(volume.prod volume))
    linarith
  have hmeas_fg : AEStronglyMeasurable
      (fun p : R3 × R3 => f p.1 * g p.2 * ‖p.1 - p.2‖⁻¹) (volume.prod volume) :=
    (hf.1.mul_prod hg.1).aestronglyMeasurable.mul coulombKernel_measurable.aestronglyMeasurable
  refine ⟨hmeas_fg, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hlin_id (u v : R3 → ℝ) (hu : Integrable u volume) (hv : Integrable v volume) :
      (∫⁻ p : R3 × R3, ENNReal.ofReal ‖u p.1 * v p.2 * ‖p.1 - p.2‖⁻¹‖ ∂(volume.prod volume)) =
        ENNReal.ofReal (2 / Real.sqrt Real.pi) *
          ∫⁻ s in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (∫ p : R3 × R3, |u p.1| * |v p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))) := by
    let G : (R3 × R3) → ℝ → ℝ≥0∞ := fun p s =>
      ENNReal.ofReal (|u p.1| * |v p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)))
    have hG_meas : AEMeasurable (Function.uncurry G)
        ((volume.prod volume).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have h1 : AEMeasurable (fun q : (R3 × R3) × ℝ => |u q.1.1| * |v q.1.2|)
          ((volume.prod volume).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
        (hu.abs.mul_prod hv.abs).aestronglyMeasurable.comp_fst.aemeasurable
      have h2 : Continuous (fun q : (R3 × R3) × ℝ => Real.exp (-(q.2 ^ 2 * ‖q.1.1 - q.1.2‖ ^ 2))) := by
        fun_prop
      exact (h1.mul h2.measurable.aemeasurable).ennreal_ofReal
    have hswap := lintegral_lintegral_swap hG_meas
    have hinner : ∀ s : ℝ, (∫⁻ p : R3 × R3, G p s ∂(volume.prod volume)) =
        ENNReal.ofReal (∫ p : R3 × R3, |u p.1| * |v p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))) := by
      intro s
      exact (ofReal_integral_eq_lintegral_ofReal (hgauss_term _ _ hu.abs hv.abs s)
        (ae_of_all _ fun _ => by positivity)).symm
    simp_rw [hinner] at hswap
    rw [← hswap, ← lintegral_const_mul'' _ hG_meas.lintegral_prod_right]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_of_prod_noAtoms (μ := volume) (ν := volume)] with p hp
    have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    have hnorm : ∀ s : ℝ, G p s =
        ENNReal.ofReal (|u p.1| * |v p.2|) * ENNReal.ofReal (Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2))) :=
      fun s => ENNReal.ofReal_mul (by positivity)
    simp_rw [hnorm]
    rw [lintegral_const_mul _ (by measurability), lintegral_gaussian_Ioi_eq hr,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hr.ne', hpi]
  have hmeas_I (u v : R3 → ℝ) (hu : Integrable u volume) (hv : Integrable v volume) :
      Measurable (fun s : ℝ => ENNReal.ofReal
        (∫ p : R3 × R3, |u p.1| * |v p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)))) := by
    apply Continuous.measurable
    apply ENNReal.continuous_ofReal.comp
    exact continuous_of_dominated
      (fun s => (hgauss_term _ _ hu.abs hv.abs s).aestronglyMeasurable)
      (fun s => ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s, sq_nonneg ‖p.1 - p.2‖])))
      (hu.abs.mul_prod hv.abs)
      (ae_of_all _ fun p => by fun_prop)
  have hbound : 2 * (∫⁻ p : R3 × R3, ENNReal.ofReal ‖f p.1 * g p.2 * ‖p.1 - p.2‖⁻¹‖ ∂(volume.prod volume)) ≤
      (∫⁻ p : R3 × R3, ENNReal.ofReal ‖f p.1 * f p.2 * ‖p.1 - p.2‖⁻¹‖ ∂(volume.prod volume)) +
      (∫⁻ p : R3 × R3, ENNReal.ofReal ‖g p.1 * g p.2 * ‖p.1 - p.2‖⁻¹‖ ∂(volume.prod volume)) := by
    rw [hlin_id f g hf.1 hg.1, hlin_id f f hf.1 hf.1, hlin_id g g hg.1 hg.1]
    have h2move : 2 * (ENNReal.ofReal (2 / Real.sqrt Real.pi) *
        ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (∫ p : R3 × R3, |f p.1| * |g p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)))) =
        ENNReal.ofReal (2 / Real.sqrt Real.pi) *
          (ENNReal.ofReal 2 * ∫⁻ s in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (∫ p : R3 × R3, |f p.1| * |g p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)))) := by
      simp [ENNReal.ofReal_ofNat, mul_left_comm]
    rw [h2move, ← mul_add]
    gcongr
    rw [← lintegral_const_mul _ (hmeas_I f g hf.1 hg.1),
      ← lintegral_add_left (hmeas_I f f hf.1 hf.1)]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
    have h1 : 0 ≤ ∫ p : R3 × R3, |f p.1| * |f p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)) :=
      integral_nonneg fun _ => by positivity
    have h2 : 0 ≤ ∫ p : R3 × R3, |g p.1| * |g p.2| * Real.exp (-(s ^ 2 * ‖p.1 - p.2‖ ^ 2)) :=
      integral_nonneg fun _ => by positivity
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add h1 h2]
    exact ENNReal.ofReal_le_ofReal (habs_le hs)
  have hfin_f : (∫⁻ p : R3 × R3, ENNReal.ofReal ‖f p.1 * f p.2 * ‖p.1 - p.2‖⁻¹‖ ∂(volume.prod volume)) < ⊤ := by
    rw [← hasFiniteIntegral_iff_norm]; exact hf.2.hasFiniteIntegral
  have hfin_g : (∫⁻ p : R3 × R3, ENNReal.ofReal ‖g p.1 * g p.2 * ‖p.1 - p.2‖⁻¹‖ ∂(volume.prod volume)) < ⊤ := by
    rw [← hasFiniteIntegral_iff_norm]; exact hg.2.hasFiniteIntegral
  have hmul_lt := lt_of_le_of_lt hbound (ENNReal.add_lt_top.mpr ⟨hfin_f, hfin_g⟩)
  by_contra htop
  rw [not_lt_top_iff] at htop
  rw [htop, ENNReal.mul_top (by norm_num)] at hmul_lt
  exact lt_irrefl ⊤ hmul_lt

theorem DirectCoulombBilinear_symm {f g : R3 → ℝ}
    (hf : CoulombIntegrable f) (hg : CoulombIntegrable g) :
    DirectCoulombBilinear f g = DirectCoulombBilinear g f := by
  unfold DirectCoulombBilinear
  congr 1
  have hfg := coulomb_cross_integrable hf hg
  have hgf := coulomb_cross_integrable hg hf
  rw [MeasureTheory.integral_prod _ hfg, MeasureTheory.integral_prod _ hgf,
    MeasureTheory.integral_integral_swap hfg]
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only
  rw [norm_sub_rev]; ring

theorem CoulombIntegrable.sub {f g : R3 → ℝ}
    (hf : CoulombIntegrable f) (hg : CoulombIntegrable g) :
    CoulombIntegrable (f - g) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  have hfg := coulomb_cross_integrable hf hg
  have hgf := coulomb_cross_integrable hg hf
  have hsum := (hf.2.add hg.2).sub (hfg.add hgf)
  refine hsum.congr (ae_of_all _ fun p => ?_)
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

theorem CoulombIntegrable.add {f g : R3 → ℝ}
    (hf : CoulombIntegrable f) (hg : CoulombIntegrable g) :
    CoulombIntegrable (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hfg := coulomb_cross_integrable hf hg
  have hgf := coulomb_cross_integrable hg hf
  have hsum := (hf.2.add hg.2).add (hfg.add hgf)
  refine hsum.congr (ae_of_all _ fun p => ?_)
  simp only [Pi.add_apply]
  ring

theorem CoulombIntegrable.const_mul {f : R3 → ℝ} (hf : CoulombIntegrable f) (c : ℝ) :
    CoulombIntegrable (fun x => c * f x) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  refine (hf.2.const_mul (c ^ 2)).congr (ae_of_all _ fun p => ?_)
  dsimp; ring

/-- Onsager's bilinear electrostatic inequality:
`2 * D(f, g) - D(g, g) ≤ D(f, f)` for all `f, g ∈ CoulombIntegrable`. -/
theorem onsager_bilinear_bound {f g : R3 → ℝ}
    (hf : CoulombIntegrable f) (hg : CoulombIntegrable g) :
    2 * DirectCoulombBilinear f g - DirectCoulomb g ≤ DirectCoulomb f := by
  have hsub := coulombKernel_posDef (hf.sub hg)
  have hfg := coulomb_cross_integrable hf hg
  have hgf := coulomb_cross_integrable hg hf
  have hrew : (fun p : R3 × R3 => (f - g) p.1 * (f - g) p.2 * ‖p.1 - p.2‖⁻¹) =
      fun p : R3 × R3 =>
        (f p.1 * f p.2 * ‖p.1 - p.2‖⁻¹ + g p.1 * g p.2 * ‖p.1 - p.2‖⁻¹) -
        (f p.1 * g p.2 * ‖p.1 - p.2‖⁻¹ + g p.1 * f p.2 * ‖p.1 - p.2‖⁻¹) := by
    ext p; simp only [Pi.sub_apply]; ring
  have hsub_eq := integral_sub (hf.2.add hg.2) (hfg.add hgf)
  have hadd1 := integral_add hf.2 hg.2
  have hadd2 := integral_add hfg hgf
  dsimp only [Pi.add_apply] at hsub_eq
  rw [hrew, hsub_eq, hadd1, hadd2] at hsub
  have hsymm := DirectCoulombBilinear_symm hf hg
  rw [DirectCoulomb_eq_bilinear hf, DirectCoulomb_eq_bilinear hg]
  unfold DirectCoulombBilinear at hsymm ⊢
  linarith

/-- Coulomb Sobolev integrability: every nonnegative density `ρ ∈ L¹(ℝ³) ∩ L^{4/3}(ℝ³)` has
finite Coulomb self-energy. -/
theorem coulombIntegrable_of_L1_L43 {ρ : R3 → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ1 : Integrable ρ volume)
    (hρ43 : Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) volume) :
    CoulombIntegrable ρ := by
  refine ⟨hρ1, ?_⟩
  let Ksq : R3 → ℝ := fun z => if ‖z‖ ≤ 1 then ‖z‖⁻¹ ^ 2 else 0
  have hKsq_int : Integrable Ksq volume := by
    let g : ℝ → ℝ := fun r => if r ≤ 1 then r⁻¹ ^ 2 else 0
    have hg : Integrable (fun z : R3 => g ‖z‖) volume := by
      rw [MeasureTheory.integrable_fun_norm_addHaar]
      have hdim : Module.finrank ℝ R3 - 1 = 2 := by simp
      rw [hdim]
      have hmaj : IntegrableOn (fun r : ℝ => if r ≤ 1 then (1 : ℝ) else 0) (Set.Ioi 0) volume := by
        have heq : Set.EqOn (fun r : ℝ => if r ≤ 1 then (1 : ℝ) else 0)
            (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℝ))) (Set.Ioi 0) := by
          intro r hr
          by_cases hle : r ≤ 1 <;> simp [hle, Set.indicator, Set.mem_Ioc, hr.out]
        refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioi
        exact ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))).integrableOn
      refine hmaj.congr_fun (fun r hr => ?_) measurableSet_Ioi
      have hr0 : r ≠ 0 := ne_of_gt hr
      dsimp [g]
      split_ifs with hle
      · simp; field_simp [hr0]
      · simp
    exact hg
  have hm1 : Integrable (fun p : R3 × R3 => ρ p.1 * ρ p.2) (volume.prod volume) := hρ1.mul_prod hρ1
  have hm2 : Integrable (fun p : R3 × R3 => (1 / 2 : ℝ) * (ρ p.1 ^ (4 / 3 : ℝ) * ρ p.2 ^ (4 / 3 : ℝ)))
      (volume.prod volume) := (hρ43.mul_prod hρ43).const_mul (1 / 2)
  have hm3 : Integrable (fun p : R3 × R3 => (1 / 4 : ℝ) * (ρ p.1 ^ (4 / 3 : ℝ) * Ksq (p.1 - p.2)))
      (volume.prod volume) := by
    let e : (R3 × R3) ≃ᵐ (R3 × R3) :=
      { toFun := fun p => (p.1, p.1 - p.2)
        invFun := fun p => (p.1, p.1 - p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        measurable_toFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
        measurable_invFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd) }
    have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
      refine ⟨e.measurable, ?_⟩
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [e.map_apply, Measure.prod_apply (e.measurable (hs.prod ht))]
      have hslice : ∀ x : R3, volume (Prod.mk x ⁻¹' (e ⁻¹' (s ×ˢ t))) =
          Set.indicator s (fun _ => volume t) x := by
        intro x
        by_cases hx : x ∈ s
        · have hpre : Prod.mk x ⁻¹' (e ⁻¹' (s ×ˢ t)) = (fun y => x - y) ⁻¹' t := by
            ext y; simp [e, hx]
          rw [hpre, Set.indicator_of_mem hx]
          have hsub_mp : MeasurePreserving (fun y : R3 => x - y) volume volume :=
            Measure.measurePreserving_sub_left volume x
          exact hsub_mp.measure_preimage ht.nullMeasurableSet
        · have hpre : Prod.mk x ⁻¹' (e ⁻¹' (s ×ˢ t)) = ∅ := by
            ext y; simp [e, hx]
          rw [hpre, measure_empty, Set.indicator_of_notMem hx]
      simp_rw [hslice]
      rw [lintegral_indicator hs, setLIntegral_const, mul_comm]
    have hprod := (hρ43.mul_prod hKsq_int).const_mul (1 / 4 : ℝ)
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod
  have hm4 : Integrable (fun p : R3 × R3 => (1 / 4 : ℝ) * (ρ p.2 ^ (4 / 3 : ℝ) * Ksq (p.1 - p.2)))
      (volume.prod volume) := by
    refine hm3.swap.congr (ae_of_all _ fun p => ?_)
    dsimp [Ksq]
    simp only [norm_sub_rev]
  have hmaj := ((hm1.add hm2).add hm3).add hm4
  refine hmaj.mono'
    ((hρ1.mul_prod hρ1).aestronglyMeasurable.mul coulombKernel_measurable.aestronglyMeasurable)
    (ae_of_all _ fun p => ?_)
  have ha : 0 ≤ ρ p.1 := hρ_nonneg p.1
  have hb : 0 ≤ ρ p.2 := hρ_nonneg p.2
  have hk : 0 ≤ ‖p.1 - p.2‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ha hb) hk)]
  dsimp only [Pi.add_apply, Ksq]
  have hn1 : 0 ≤ ρ p.1 * ρ p.2 := mul_nonneg ha hb
  have hn2 : 0 ≤ ρ p.1 ^ (4 / 3 : ℝ) := Real.rpow_nonneg ha _
  have hn3 : 0 ≤ ρ p.2 ^ (4 / 3 : ℝ) := Real.rpow_nonneg hb _
  split_ifs with hle
  · -- ‖p.1 - p.2‖ ≤ 1: use u * v * w ≤ u^2 / 2 + v^4 / 4 + w^4 / 4
    let u : ℝ := ρ p.1 ^ (2 / 3 : ℝ) * ρ p.2 ^ (2 / 3 : ℝ)
    let v : ℝ := ρ p.1 ^ (1 / 3 : ℝ) * (‖p.1 - p.2‖⁻¹) ^ (1 / 2 : ℝ)
    let w : ℝ := ρ p.2 ^ (1 / 3 : ℝ) * (‖p.1 - p.2‖⁻¹) ^ (1 / 2 : ℝ)
    have hu2 : u ^ 2 = ρ p.1 ^ (4 / 3 : ℝ) * ρ p.2 ^ (4 / 3 : ℝ) := by
      dsimp [u]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul ha, ← Real.rpow_mul hb]
      norm_num
    have hv4 : v ^ 4 = ρ p.1 ^ (4 / 3 : ℝ) * ‖p.1 - p.2‖⁻¹ ^ 2 := by
      dsimp [v]
      rw [mul_pow, ← Real.rpow_natCast (ρ p.1 ^ _), ← Real.rpow_natCast (‖p.1 - p.2‖⁻¹ ^ _),
          ← Real.rpow_mul ha, ← Real.rpow_mul hk]
      norm_num
    have hw4 : w ^ 4 = ρ p.2 ^ (4 / 3 : ℝ) * ‖p.1 - p.2‖⁻¹ ^ 2 := by
      dsimp [w]
      rw [mul_pow, ← Real.rpow_natCast (ρ p.2 ^ _), ← Real.rpow_natCast (‖p.1 - p.2‖⁻¹ ^ _),
          ← Real.rpow_mul hb, ← Real.rpow_mul hk]
      norm_num
    have hprod : u * v * w = ρ p.1 * ρ p.2 * ‖p.1 - p.2‖⁻¹ := by
      have ha1 : ρ p.1 ^ (2 / 3 : ℝ) * ρ p.1 ^ (1 / 3 : ℝ) = ρ p.1 := by
        rw [← Real.rpow_add_of_nonneg ha (by positivity) (by positivity)]
        norm_num
      have hb1 : ρ p.2 ^ (2 / 3 : ℝ) * ρ p.2 ^ (1 / 3 : ℝ) = ρ p.2 := by
        rw [← Real.rpow_add_of_nonneg hb (by positivity) (by positivity)]
        norm_num
      have hk1 : (‖p.1 - p.2‖⁻¹) ^ (1 / 2 : ℝ) * (‖p.1 - p.2‖⁻¹) ^ (1 / 2 : ℝ) = ‖p.1 - p.2‖⁻¹ := by
        rw [← Real.rpow_add_of_nonneg hk (by positivity) (by positivity)]
        norm_num
      calc
        u * v * w = (ρ p.1 ^ (2 / 3 : ℝ) * ρ p.1 ^ (1 / 3 : ℝ)) *
            (ρ p.2 ^ (2 / 3 : ℝ) * ρ p.2 ^ (1 / 3 : ℝ)) *
            ((‖p.1 - p.2‖⁻¹) ^ (1 / 2 : ℝ) * (‖p.1 - p.2‖⁻¹) ^ (1 / 2 : ℝ)) := by
          dsimp [u, v, w]; ring
        _ = ρ p.1 * ρ p.2 * ‖p.1 - p.2‖⁻¹ := by rw [ha1, hb1, hk1]
    have hyoung : u * v * w ≤ (1 / 2 : ℝ) * u ^ 2 + (1 / 4 : ℝ) * v ^ 4 + (1 / 4 : ℝ) * w ^ 4 := by
      nlinarith [sq_nonneg (u - v * w), sq_nonneg (v ^ 2 - w ^ 2)]
    rw [hprod, hu2, hv4, hw4] at hyoung
    linarith
  · -- ‖p.1 - p.2‖ > 1: ‖p.1 - p.2‖⁻¹ ≤ 1
    have hgt : 1 < ‖p.1 - p.2‖ := lt_of_not_ge hle
    have hinv_le : ‖p.1 - p.2‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt.le
    have hle1 : ρ p.1 * ρ p.2 * ‖p.1 - p.2‖⁻¹ ≤ ρ p.1 * ρ p.2 :=
      mul_le_of_le_one_right hn1 hinv_le
    linarith [mul_nonneg hn2 hn3]

/-! ### Unit-Sphere Probability Measure, Slice Formula, and Newton's Shell and Ball Theorems -/

/-- Normalized uniform probability measure on the unit sphere `S² ⊂ ℝ³`:
`μ_{S²} = (4π)⁻¹ • (volume : Measure R3).toSphere`. -/
noncomputable def unitSphereMeasure : Measure (Metric.sphere (0 : R3) 1) :=
  ENNReal.ofReal (4 * Real.pi)⁻¹ • (volume : Measure R3).toSphere

theorem toSphere_univ_R3 :
    (volume : Measure R3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  have hdim : (Module.finrank ℝ R3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  rw [hdim]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

instance instIsProbabilityMeasureUnitSphereMeasure : IsProbabilityMeasure unitSphereMeasure where
  measure_univ := by
    unfold unitSphereMeasure
    rw [smul_apply, toSphere_univ_R3, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

theorem toSphere_eq_smul_unitSphereMeasure :
    (volume : Measure R3).toSphere = ENNReal.ofReal (4 * Real.pi) • unitSphereMeasure := by
  unfold unitSphereMeasure
  rw [smul_smul, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]

instance instNoAtomsUnitSphereMeasure : NullSingletonClass unitSphereMeasure where
  measure_singleton ω := by
    unfold unitSphereMeasure
    rw [smul_apply, Measure.toSphere_apply' volume (measurableSet_singleton ω)]
    have hne_top : (ℝ ∙ (ω : R3)) ≠ ⊤ := by
      intro htop
      let v0 : R3 := WithLp.toLp 2 ![1, 0, 0]
      let v1 : R3 := WithLp.toLp 2 ![0, 1, 0]
      have he0 : v0 ∈ (ℝ ∙ (ω : R3)) := by rw [htop]; trivial
      have he1 : v1 ∈ (ℝ ∙ (ω : R3)) := by rw [htop]; trivial
      rw [Submodule.mem_span_singleton] at he0 he1
      rcases he0 with ⟨a, ha⟩
      rcases he1 with ⟨b, hb⟩
      have ha0 : a * (ω : R3).ofLp 0 = 1 := by
        simpa [v0] using congr_arg (fun v : R3 => v.ofLp 0) ha
      have ha1 : a * (ω : R3).ofLp 1 = 0 := by
        simpa [v0] using congr_arg (fun v : R3 => v.ofLp 1) ha
      have hb1 : b * (ω : R3).ofLp 1 = 1 := by
        simpa [v1] using congr_arg (fun v : R3 => v.ofLp 1) hb
      have hane : a ≠ 0 := fun h => by simp [h] at ha0
      have hw1 : (ω : R3).ofLp 1 = 0 := (mul_eq_zero.mp ha1).resolve_left hane
      simp [hw1] at hb1
    have hsub : Set.Ioo (0 : ℝ) 1 • ((↑) '' ({ω} : Set (Metric.sphere (0 : R3) 1))) ⊆
        ((ℝ ∙ (ω : R3)) : Set R3) := by
      rintro _ ⟨r, _, v, ⟨ω', hω', rfl⟩, rfl⟩
      rw [Set.mem_singleton_iff.mp hω']
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
    have hzero : (volume : Measure R3)
        (Set.Ioo (0 : ℝ) 1 • ((↑) '' ({ω} : Set (Metric.sphere (0 : R3) 1)))) = 0 :=
      measure_mono_null hsub (Measure.addHaar_submodule volume (ℝ ∙ (ω : R3)) hne_top)
    rw [hzero, mul_zero, smul_zero]

/-- Polar-coordinate decomposition of any `L¹(ℝ³)` integral over `(0, ∞) × S²`. -/
theorem integral_polar_R3 {f : R3 → ℝ} (hf : Integrable f volume) :
    (∫ x : R3, f x) =
      4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 *
        ∫ ω : Metric.sphere (0 : R3) 1, f (r • ω.1) ∂unitSphereMeasure := by
  have hdim : Module.finrank ℝ R3 - 1 = 2 := by simp
  let g : ({(0 : R3)}ᶜ : Set R3) → ℝ := fun x => f x.1
  let gp : Metric.sphere (0 : R3) 1 × Set.Ioi (0 : ℝ) → ℝ := fun p => f (p.2.1 • p.1.1)
  have hcomp_eq : gp ∘ homeomorphUnitSphereProd R3 = g := by
    ext x
    dsimp [gp, g]
    rw [← homeomorphUnitSphereProd_symm_apply_coe R3 (homeomorphUnitSphereProd R3 x),
      Homeomorph.symm_apply_apply]
  have hg_int : Integrable g ((volume : Measure R3).comap (↑)) := by
    have hf_on : IntegrableOn f ({(0 : R3)}ᶜ : Set R3) volume := hf.integrableOn
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf_on
  have hmp := (volume : Measure R3).measurePreserving_homeomorphUnitSphereProd
  have hp_int : Integrable gp
      ((volume : Measure R3).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have hg_int' : Integrable (gp ∘ homeomorphUnitSphereProd R3) ((volume : Measure R3).comap (↑)) := by
      rwa [hcomp_eq]
    have h1 := (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _) (g := gp)).mp hg_int'
    simpa [hdim] using h1
  calc
    (∫ x : R3, f x) = ∫ x : ({(0 : R3)}ᶜ : Set R3), g x ∂((volume : Measure R3).comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ p : Metric.sphere (0 : R3) 1 × Set.Ioi (0 : ℝ), gp p
          ∂((volume : Measure R3).toSphere.prod (Measure.volumeIoiPow 2)) := by
      have hcomp := hmp.integral_comp (Homeomorph.measurableEmbedding _) gp
      have hcomp_pt : ∀ x, gp (homeomorphUnitSphereProd R3 x) = g x := congr_fun hcomp_eq
      simp_rw [hcomp_pt, hdim] at hcomp
      exact hcomp
    _ = ∫ r : Set.Ioi (0 : ℝ),
          (∫ ω : Metric.sphere (0 : R3) 1, f (r.1 • ω.1) ∂(volume : Measure R3).toSphere)
          ∂(Measure.volumeIoiPow 2) :=
      MeasureTheory.integral_prod_symm _ hp_int
    _ = ∫ r : Set.Ioi (0 : ℝ),
          (4 * Real.pi * ∫ ω : Metric.sphere (0 : R3) 1, f (r.1 • ω.1) ∂unitSphereMeasure)
          ∂(Measure.volumeIoiPow 2) := by
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only
      rw [toSphere_eq_smul_unitSphereMeasure, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal (by positivity)]
    _ = 4 * Real.pi * ∫ r : Set.Ioi (0 : ℝ),
          (∫ ω : Metric.sphere (0 : R3) 1, f (r.1 • ω.1) ∂unitSphereMeasure)
          ∂(Measure.volumeIoiPow 2) :=
      integral_const_mul _ _
    _ = 4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 *
          ∫ ω : Metric.sphere (0 : R3) 1, f (r • ω.1) ∂unitSphereMeasure := by
      congr 1
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul
          ((measurable_subtype_coe.pow_const 2).real_toNNReal),
        integral_subtype_comap measurableSet_Ioi fun a =>
          Real.toNNReal (a ^ 2) • ∫ ω : Metric.sphere (0 : R3) 1, f (a • ω.1) ∂unitSphereMeasure]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]

/-- Polar-coordinate decomposition of an integral over `Metric.ball (0 : R3) R` (`0 ≤ R`). -/
theorem integral_ball_polar_R3 {f : R3 → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : IntegrableOn f (Metric.ball (0 : R3) R) volume) :
    (∫ x in Metric.ball (0 : R3) R, f x) =
      4 * Real.pi * ∫ r in (0 : ℝ)..R, r ^ 2 *
        ∫ ω : Metric.sphere (0 : R3) 1, f (r • ω.1) ∂unitSphereMeasure := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp
  · have hind_int : Integrable (Set.indicator (Metric.ball (0 : R3) R) f) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr hf
    rw [← integral_indicator measurableSet_ball, integral_polar_R3 hind_int]
    congr 1
    have hcongr : Set.EqOn
        (fun r : ℝ => r ^ 2 * ∫ ω : Metric.sphere (0 : R3) 1,
          Set.indicator (Metric.ball (0 : R3) R) f (r • ω.1) ∂unitSphereMeasure)
        (Set.indicator (Set.Iio R) (fun r : ℝ => r ^ 2 *
          ∫ ω : Metric.sphere (0 : R3) 1, f (r • ω.1) ∂unitSphereMeasure))
        (Set.Ioi (0 : ℝ)) := by
      intro r hr
      have hr_pos : 0 < r := hr
      by_cases hlt : r < R
      · dsimp only
        rw [Set.indicator_of_mem (show r ∈ Set.Iio R from hlt)]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        have hmem : r • ω.1 ∈ Metric.ball (0 : R3) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le,
            norm_eq_of_mem_sphere ω, mul_one]
          exact hlt
        exact Set.indicator_of_mem hmem _
      · dsimp only
        rw [Set.indicator_of_notMem (show r ∉ Set.Iio R from hlt)]
        have hzero : ∀ ω : Metric.sphere (0 : R3) 1,
            Set.indicator (Metric.ball (0 : R3) R) f (r • ω.1) = 0 := by
          intro ω
          have hnot : r • ω.1 ∉ Metric.ball (0 : R3) R := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le,
              norm_eq_of_mem_sphere ω, mul_one]
            exact hlt
          exact Set.indicator_of_notMem hnot _
        simp [hzero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hRpos.le]

/-- Standard first basis vector `e₀ = (1, 0, 0)` in `ℝ³`. -/
noncomputable def e0R3 : R3 := WithLp.toLp 2 ![1, 0, 0]

@[simp]
theorem norm_e0R3 : ‖e0R3‖ = 1 := by
  have hsq : ‖e0R3‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    have h0 : e0R3.ofLp 0 = 1 := rfl
    have h1 : e0R3.ofLp 1 = 0 := rfl
    have h2 : e0R3.ofLp 2 = 0 := rfl
    simp [h0, h1, h2]
  nlinarith [norm_nonneg e0R3]

/-- Orthogonal alignment: every `z ∈ ℝ³` is the image of `‖z‖ • e₀` under an orthogonal transformation. -/
theorem exists_linearIsometryEquiv_align (z : R3) :
    ∃ U : R3 ≃ₗᵢ[ℝ] R3, U (‖z‖ • e0R3) = z := by
  let v : R3 := ‖z‖ • e0R3
  have hv : ‖v‖ = ‖z‖ := by
    simp [v, norm_smul]
  exact ⟨Submodule.reflection (ℝ ∙ (v - z))ᗮ, Submodule.reflection_sub hv⟩

/-- Cylindrical coordinate measurable equivalence `ℝ × ℝ² ≃ᵐ ℝ³` sending `(w, u)` to `(w, u₀, u₁)`. -/
noncomputable def cylEquiv : ℝ × R2 ≃ᵐ R3 :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))).symm

theorem measurePreserving_cylEquiv : MeasurePreserving cylEquiv (volume.prod volume) volume := by
  unfold cylEquiv
  refine MeasurePreserving.symm _ ?_
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans ?_
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
  exact (MeasurePreserving.id volume).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm

theorem norm_sq_cylEquiv (w : ℝ) (u : R2) :
    ‖cylEquiv (w, u)‖ ^ 2 = w ^ 2 + ‖u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
  have hc0 : (cylEquiv (w, u)).ofLp 0 = w := rfl
  have hc1 : (cylEquiv (w, u)).ofLp 1 = u.ofLp 0 := rfl
  have hc2 : (cylEquiv (w, u)).ofLp 2 = u.ofLp 1 := rfl
  simp only [Real.norm_eq_abs, sq_abs, hc0, hc1, hc2]
  ring

theorem norm_sq_sub_cylEquiv (d w : ℝ) (u : R2) :
    ‖d • e0R3 - cylEquiv (w, u)‖ ^ 2 = ‖u‖ ^ 2 + (w - d) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
  have hc0 : (cylEquiv (w, u)).ofLp 0 = w := rfl
  have hc1 : (cylEquiv (w, u)).ofLp 1 = u.ofLp 0 := rfl
  have hc2 : (cylEquiv (w, u)).ofLp 2 = u.ofLp 1 := rfl
  have he0 : e0R3.ofLp 0 = 1 := rfl
  have he1 : e0R3.ofLp 1 = 0 := rfl
  have he2 : e0R3.ofLp 2 = 0 := rfl
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
    hc0, hc1, hc2, he0, he1, he2]
  ring

/-- Every continuous function on `ℝ³` is integrable on every open ball. -/
theorem integrableOn_ball_of_continuous {f : R3 → ℝ} (hf : Continuous f) (x : R3) (R : ℝ) :
    IntegrableOn f (Metric.ball x R) volume := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hf.continuousOn
  have hconst : IntegrableOn (fun _ : R3 => C) (Metric.ball x R) volume :=
    integrableOn_const measure_ball_lt_top.ne
  refine hconst.mono' hf.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact hC y (Metric.ball_subset_closedBall hy)

/-- Continuity of the spherical average `t ↦ ∫ ω, φ ‖z - t • ω.1‖ ∂unitSphereMeasure`
for any continuous `φ : ℝ → ℝ`. -/
theorem continuous_spherical_avg {φ : ℝ → ℝ} (hφ : Continuous φ) (z : R3) :
    Continuous (fun t : ℝ => ∫ ω : Metric.sphere (0 : R3) 1, φ ‖z - t • ω.1‖ ∂unitSphereMeasure) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ‖z‖ + (|t₀| + 1))).exists_bound_of_continuousOn
    hφ.continuousOn
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun t => ?_) ⟨C, ?_⟩ (ae_of_all _ fun ω => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    refine ae_of_all _ fun ω => ?_
    have ht_abs : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith [abs_sub_abs_le_abs_sub t t₀]
    have hnorm_le : ‖z - t • ω.1‖ ≤ ‖z‖ + (|t₀| + 1) := by
      calc
        ‖z - t • ω.1‖ ≤ ‖z‖ + ‖t • ω.1‖ := norm_sub_le _ _
        _ = ‖z‖ + |t| := by simp [norm_smul, norm_eq_of_mem_sphere ω]
        _ ≤ ‖z‖ + (|t₀| + 1) := by linarith
    exact hC ‖z - t • ω.1‖ ⟨norm_nonneg _, hnorm_le⟩
  · exact (hφ.comp (continuous_const.sub (continuous_id.smul continuous_const)).norm).continuousAt

private lemma integral_zero_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (q : ℝ) :
    HasDerivAt (fun x => ∫ τ in (0 : ℝ)..x, f τ) (f q) q :=
  (hf.integral_hasStrictDerivAt 0 q).hasDerivAt

private lemma hasDerivAt_comp' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' (f x)) :
    HasDerivAt (fun t => g (f t)) (g' * f') x :=
  (hg.comp x hf).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

private lemma hasDerivAt_cmul' (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x :=
  (hf.const_mul c).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

private lemma hasDerivAt_sub' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x :=
  (hf.sub hg).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

private lemma hasDerivAt_divc' (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t / c) (f' / c) x :=
  (hf.div_const c).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

/-- Cylindrical evaluation of `∫_{ball 0 r} φ ‖z - y‖ dy` for continuous `φ`, `z : R3`, and `r ≥ 0`. -/
theorem ball_integral_cylindrical {φ : ℝ → ℝ} (hφ : Continuous φ) (z : R3) {r : ℝ} (hr : 0 ≤ r) :
    let h : ℝ → ℝ := fun q => φ (Real.sqrt (max 0 q))
    let G₁ : ℝ → ℝ := fun q => ∫ τ in (0 : ℝ)..q, h τ
    (∫ y in Metric.ball (0 : R3) r, φ ‖z - y‖) =
      Real.pi * ∫ w in (-r)..r, (G₁ (r ^ 2 + ‖z‖ ^ 2 - 2 * ‖z‖ * w) - G₁ ((w - ‖z‖) ^ 2)) := by
  intro h G₁
  have hh_cont : Continuous h :=
    hφ.comp (Real.continuous_sqrt.comp (continuous_const.max continuous_id))
  have hG₁_deriv : ∀ q : ℝ, HasDerivAt G₁ (h q) q := integral_zero_hasDerivAt hh_cont
  have hG₁_cont : Continuous G₁ :=
    continuous_iff_continuousAt.mpr fun q => (hG₁_deriv q).continuousAt
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · let d : ℝ := ‖z‖
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_align z
    let f₁ : R3 → ℝ := Set.indicator (Metric.ball (0 : R3) r) (fun y => φ ‖z - y‖)
    let f₀ : R3 → ℝ := Set.indicator (Metric.ball (0 : R3) r) (fun y => φ ‖d • e0R3 - y‖)
    have hf₁_comp : ∀ y : R3, f₁ (U y) = f₀ y := by
      intro y
      have hball : U y ∈ Metric.ball (0 : R3) r ↔ y ∈ Metric.ball (0 : R3) r := by
        simp [Metric.mem_ball, dist_zero_right]
      have hdist : ‖z - U y‖ = ‖d • e0R3 - y‖ := by
        rw [← hU, ← map_sub, LinearIsometryEquiv.norm_map]
      by_cases hy : y ∈ Metric.ball (0 : R3) r
      · dsimp only [f₁, f₀]
        rw [Set.indicator_of_mem (hball.mpr hy), Set.indicator_of_mem hy, hdist]
      · dsimp only [f₁, f₀]
        rw [Set.indicator_of_notMem (mt hball.mp hy), Set.indicator_of_notMem hy]
    have hf₀_int : Integrable f₀ volume :=
      (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_ball_of_continuous (hφ.comp (continuous_const.sub continuous_id).norm) 0 r)
    have hcyl_int : Integrable (fun p : ℝ × R2 => f₀ (cylEquiv p)) (volume.prod volume) :=
      (measurePreserving_cylEquiv.integrable_comp_emb cylEquiv.measurableEmbedding).mpr hf₀_int
    have hrot : (∫ y in Metric.ball (0 : R3) r, φ ‖z - y‖) =
        ∫ w : ℝ, ∫ u : R2, f₀ (cylEquiv (w, u)) := by
      rw [← integral_indicator measurableSet_ball,
        ← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding f₁]
      simp_rw [hf₁_comp]
      rw [← measurePreserving_cylEquiv.integral_comp cylEquiv.measurableEmbedding f₀,
        MeasureTheory.integral_prod _ hcyl_int]
    rw [hrot]
    have hslice : ∀ w : ℝ, (∫ u : R2, f₀ (cylEquiv (w, u))) =
        Set.indicator (Set.Ioo (-r) r)
          (fun w => Real.pi * (G₁ (r ^ 2 + d ^ 2 - 2 * d * w) - G₁ ((w - d) ^ 2))) w := by
      intro w
      by_cases hw : w ∈ Set.Ioo (-r) r
      · rw [Set.indicator_of_mem hw]
        have hw_abs : |w| < r := abs_lt.mpr hw
        have hdiff_pos : 0 < r ^ 2 - w ^ 2 := by
          nlinarith [sq_abs w, abs_nonneg w]
        let ρ : ℝ := Real.sqrt (r ^ 2 - w ^ 2)
        have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hdiff_pos
        have hρ_sq : ρ ^ 2 = r ^ 2 - w ^ 2 := Real.sq_sqrt hdiff_pos.le
        let gw : ℝ → ℝ := fun s => if s < ρ then φ (Real.sqrt (s ^ 2 + (w - d) ^ 2)) else 0
        have hu_eq : ∀ u : R2, f₀ (cylEquiv (w, u)) = gw ‖u‖ := by
          intro u
          have hmem : cylEquiv (w, u) ∈ Metric.ball (0 : R3) r ↔ ‖u‖ < ρ := by
            rw [Metric.mem_ball, dist_zero_right]
            constructor
            · intro hlt
              have hsq : ‖cylEquiv (w, u)‖ ^ 2 < r ^ 2 :=
                pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
              rw [norm_sq_cylEquiv] at hsq
              have hu2 : ‖u‖ ^ 2 < ρ ^ 2 := by linarith
              nlinarith [norm_nonneg u, hρ_pos]
            · intro hlt
              have hu2 : ‖u‖ ^ 2 < ρ ^ 2 :=
                pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
              have hsq : ‖cylEquiv (w, u)‖ ^ 2 < r ^ 2 := by
                rw [norm_sq_cylEquiv]; linarith
              nlinarith [norm_nonneg (cylEquiv (w, u)), hr_pos]
          have hnorm_sub : ‖d • e0R3 - cylEquiv (w, u)‖ = Real.sqrt (‖u‖ ^ 2 + (w - d) ^ 2) := by
            rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_sub_cylEquiv]
          by_cases hu : ‖u‖ < ρ
          · simp [f₀, gw, hmem.mpr hu, hu, hnorm_sub]
          · simp [f₀, gw, mt hmem.mp hu, hu]
        simp_rw [hu_eq]
        have h2d := MeasureTheory.integral_fun_norm_addHaar (E := R2) (μ := volume) gw
        have hdim2 : Module.finrank ℝ R2 = 2 := by simp
        have hvol2 : volume.real (Metric.ball (0 : R2) 1) = Real.pi := by
          rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_two]
          simp [ENNReal.toReal_ofReal Real.pi_pos.le]
        rw [hdim2, hvol2] at h2d
        rw [h2d]
        simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
        rw [← mul_assoc]
        have hs_congr : Set.EqOn (fun s : ℝ => s * gw s)
            (Set.indicator (Set.Iio ρ) (fun s : ℝ => s * φ (Real.sqrt (s ^ 2 + (w - d) ^ 2))))
            (Set.Ioi (0 : ℝ)) := by
          intro s _
          by_cases hs : s < ρ <;> simp [gw, hs]
        rw [setIntegral_congr_fun measurableSet_Ioi hs_congr,
          setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ_pos.le]
        let P : ℝ → ℝ := fun s => (1 / 2 : ℝ) * G₁ (s ^ 2 + (w - d) ^ 2)
        have hP_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) ρ,
            HasDerivAt P (s * φ (Real.sqrt (s ^ 2 + (w - d) ^ 2))) s := by
          intro s _
          have hq : HasDerivAt (fun t : ℝ => t ^ 2 + (w - d) ^ 2) (2 * s) s :=
            (((hasDerivAt_pow 2 s).add_const ((w - d) ^ 2)).congr_of_eventuallyEq
              (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
          have hd0 := hasDerivAt_cmul' (1 / 2 : ℝ) (hasDerivAt_comp' hq (hG₁_deriv (s ^ 2 + (w - d) ^ 2)))
          refine hd0.congr_deriv ?_
          dsimp only [h]; rw [max_eq_right (by positivity)]; ring
        have hs_ii : IntervalIntegrable (fun s : ℝ => s * φ (Real.sqrt (s ^ 2 + (w - d) ^ 2)))
            volume 0 ρ := by
          apply Continuous.intervalIntegrable; fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv hs_ii]
        dsimp only [P]
        have harg : ρ ^ 2 + (w - d) ^ 2 = r ^ 2 + d ^ 2 - 2 * d * w := by
          rw [hρ_sq]; ring
        have harg0 : (0 : ℝ) ^ 2 + (w - d) ^ 2 = (w - d) ^ 2 := by ring
        rw [harg, harg0]
        ring
      · rw [Set.indicator_of_notMem hw]
        have hw_ge : r ≤ |w| := le_of_not_gt (mt abs_lt.mp hw)
        have hzero : ∀ u : R2, f₀ (cylEquiv (w, u)) = 0 := by
          intro u
          have hnot : cylEquiv (w, u) ∉ Metric.ball (0 : R3) r := by
            rw [Metric.mem_ball, dist_zero_right, not_lt]
            have hsq : r ^ 2 ≤ ‖cylEquiv (w, u)‖ ^ 2 := by
              rw [norm_sq_cylEquiv]
              nlinarith [sq_abs w, sq_nonneg ‖u‖, hr_pos]
            nlinarith [norm_nonneg (cylEquiv (w, u)), hr_pos]
          exact Set.indicator_of_notMem hnot _
        simp [hzero]
    simp_rw [hslice]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      intervalIntegral.integral_const_mul]

/-- Spherical slice integral theorem: for any continuous `φ : ℝ → ℝ`, `z ≠ 0` in `ℝ³`, and `R > 0`,
`∫ ω, φ ‖z - R • ω.1‖ ∂unitSphereMeasure = (1 / (2 * ‖z‖ * R)) * ∫ u in |R - ‖z‖|..(R + ‖z‖), u * φ u`. -/
theorem spherical_slice_integral {φ : ℝ → ℝ} (hφ : Continuous φ)
    {z : R3} (hz : z ≠ 0) {R : ℝ} (hR : 0 < R) :
    (∫ ω : Metric.sphere (0 : R3) 1, φ ‖z - R • ω.1‖ ∂unitSphereMeasure) =
      (1 / (2 * ‖z‖ * R)) * ∫ u in |R - ‖z‖|..(R + ‖z‖), u * φ u := by
  let d : ℝ := ‖z‖
  have hd : 0 < d := norm_pos_iff.mpr hz
  let S : ℝ → ℝ := fun t => ∫ ω : Metric.sphere (0 : R3) 1, φ ‖z - t • ω.1‖ ∂unitSphereMeasure
  have hS_cont : Continuous S := continuous_spherical_avg hφ z
  let B : ℝ → ℝ := fun r => ∫ y in Metric.ball (0 : R3) r, φ ‖z - y‖
  let h : ℝ → ℝ := fun q => φ (Real.sqrt (max 0 q))
  have hh_cont : Continuous h := hφ.comp (Real.continuous_sqrt.comp (continuous_const.max continuous_id))
  let G₁ : ℝ → ℝ := fun q => ∫ τ in (0 : ℝ)..q, h τ
  have hG₁_deriv : ∀ q : ℝ, HasDerivAt G₁ (h q) q := integral_zero_hasDerivAt hh_cont
  have hG₁_cont : Continuous G₁ :=
    continuous_iff_continuousAt.mpr fun q => (hG₁_deriv q).continuousAt
  let G₂ : ℝ → ℝ := fun q => ∫ τ in (0 : ℝ)..q, G₁ τ
  have hG₂_deriv : ∀ q : ℝ, HasDerivAt G₂ (G₁ q) q := integral_zero_hasDerivAt hG₁_cont
  let G₃ : ℝ → ℝ := fun v => ∫ u in (0 : ℝ)..v, G₁ (u ^ 2)
  have hG₃_deriv : ∀ v : ℝ, HasDerivAt G₃ (G₁ (v ^ 2)) v :=
    integral_zero_hasDerivAt (hG₁_cont.comp (continuous_pow 2))
  -- 1. Polar derivative of B at R:
  have hB_polar_eq : B =ᶠ[𝓝 R] fun r => 4 * Real.pi * ∫ t in (0 : ℝ)..r, t ^ 2 * S t := by
    filter_upwards [Ioi_mem_nhds hR] with r hr_pos
    exact integral_ball_polar_R3 (le_of_lt hr_pos)
      (integrableOn_ball_of_continuous (hφ.comp (continuous_const.sub continuous_id).norm) 0 r)
  have hderiv_polar : HasDerivAt B (4 * Real.pi * (R ^ 2 * S R)) R :=
    (hasDerivAt_cmul' (4 * Real.pi) (integral_zero_hasDerivAt ((continuous_pow 2).mul hS_cont) R)).congr_of_eventuallyEq
      hB_polar_eq
  -- 2. Closed-form expression for B(r) for r > 0 via G₂ and G₃, and its derivative at R:
  let Bcyl : ℝ → ℝ := fun r =>
    Real.pi * ((G₂ ((r + d) ^ 2) - G₂ ((r - d) ^ 2)) / (2 * d) - (G₃ (r - d) - G₃ (-r - d)))
  have hB_cyl_eq : B =ᶠ[𝓝 R] Bcyl := by
    filter_upwards [Ioi_mem_nhds hR] with r hr_pos
    have h1 := ball_integral_cylindrical hφ z (le_of_lt hr_pos)
    dsimp only [B, Bcyl] at h1 ⊢
    rw [h1]
    congr 1
    have hii1 : IntervalIntegrable (fun w : ℝ => G₁ (r ^ 2 + d ^ 2 - 2 * d * w)) volume (-r) r :=
      (hG₁_cont.comp (by fun_prop)).intervalIntegrable _ _
    have hii2 : IntervalIntegrable (fun w : ℝ => G₁ ((w - d) ^ 2)) volume (-r) r :=
      (hG₁_cont.comp (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hii1 hii2]
    have hint1 : (∫ w in (-r)..r, G₁ (r ^ 2 + d ^ 2 - 2 * d * w)) =
        (G₂ ((r + d) ^ 2) - G₂ ((r - d) ^ 2)) / (2 * d) := by
      let P₁ : ℝ → ℝ := fun w => -(1 / (2 * d)) * G₂ (r ^ 2 + d ^ 2 - 2 * d * w)
      have hP₁ : ∀ w ∈ Set.uIcc (-r) r, HasDerivAt P₁ (G₁ (r ^ 2 + d ^ 2 - 2 * d * w)) w := by
        intro w _
        have hlin : HasDerivAt (fun t : ℝ => r ^ 2 + d ^ 2 - 2 * d * t) (-(2 * d)) w :=
          (hasDerivAt_sub' (hasDerivAt_const w _) (hasDerivAt_cmul' (2 * d) (hasDerivAt_id w))).congr_deriv (by ring)
        have hd0 := hasDerivAt_cmul' (-(1 / (2 * d))) (hasDerivAt_comp' hlin (hG₂_deriv (r ^ 2 + d ^ 2 - 2 * d * w)))
        exact hd0.congr_deriv (by field_simp [hd.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP₁ hii1]
      dsimp only [P₁]
      rw [show r ^ 2 + d ^ 2 - 2 * d * r = (r - d) ^ 2 by ring,
        show r ^ 2 + d ^ 2 - 2 * d * (-r) = (r + d) ^ 2 by ring]; ring
    have hint2 : (∫ w in (-r)..r, G₁ ((w - d) ^ 2)) = G₃ (r - d) - G₃ (-r - d) := by
      have hP₂ : ∀ w ∈ Set.uIcc (-r) r, HasDerivAt (fun w => G₃ (w - d)) (G₁ ((w - d) ^ 2)) w := fun w _ =>
        (hasDerivAt_comp' (((hasDerivAt_id w).sub_const d).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
          (hG₃_deriv (w - d))).congr_deriv (mul_one _)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hP₂ hii2
    rw [hint1, hint2]
  have hderiv_cyl : HasDerivAt B (Real.pi * ((R / d) * (G₁ ((R + d) ^ 2) - G₁ ((R - d) ^ 2)))) R := by
    have hd1 : HasDerivAt (fun r : ℝ => G₂ ((r + d) ^ 2)) (G₁ ((R + d) ^ 2) * (2 * (R + d))) R :=
      hasDerivAt_comp' (((((hasDerivAt_id R).add_const d).pow 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)) (hG₂_deriv ((R + d) ^ 2))
    have hd2 : HasDerivAt (fun r : ℝ => G₂ ((r - d) ^ 2)) (G₁ ((R - d) ^ 2) * (2 * (R - d))) R :=
      hasDerivAt_comp' (((((hasDerivAt_id R).sub_const d).pow 2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)) (hG₂_deriv ((R - d) ^ 2))
    have hd3 : HasDerivAt (fun r : ℝ => G₃ (r - d)) (G₁ ((R - d) ^ 2)) R :=
      (hasDerivAt_comp' (((hasDerivAt_id R).sub_const d).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
        (hG₃_deriv (R - d))).congr_deriv (mul_one _)
    have hd4 : HasDerivAt (fun r : ℝ => G₃ (-r - d)) (-G₁ ((R + d) ^ 2)) R :=
      (hasDerivAt_comp' (((hasDerivAt_id R).neg.sub_const d).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
        (hG₃_deriv (-R - d))).congr_deriv (by rw [show (-R - d) ^ 2 = (R + d) ^ 2 by ring]; ring)
    have hBcyl : HasDerivAt Bcyl
        (Real.pi * ((R / d) * (G₁ ((R + d) ^ 2) - G₁ ((R - d) ^ 2)))) R :=
      (hasDerivAt_cmul' Real.pi (hasDerivAt_sub' (hasDerivAt_divc' (2 * d) (hasDerivAt_sub' hd1 hd2))
        (hasDerivAt_sub' hd3 hd4))).congr_deriv (by field_simp [hd.ne']; ring)
    exact hBcyl.congr_of_eventuallyEq hB_cyl_eq
  have heq_deriv := hderiv_polar.unique hderiv_cyl
  -- 3. Change variable τ = u^2 on [|R - d|, R + d]:
  have hu_int : (∫ u in |R - d|..(R + d), u * φ u) =
      (1 / 2 : ℝ) * (G₁ ((R + d) ^ 2) - G₁ ((R - d) ^ 2)) := by
    let H : ℝ → ℝ := fun u => (1 / 2 : ℝ) * G₁ (u ^ 2)
    have hle_ab : |R - d| ≤ R + d := abs_le.mpr ⟨by linarith, by linarith⟩
    have hH : ∀ u ∈ Set.uIcc |R - d| (R + d), HasDerivAt H (u * φ u) u := by
      rw [Set.uIcc_of_le hle_ab]
      intro u hu
      have hu_nn : 0 ≤ u := le_trans (abs_nonneg _) hu.1
      refine (hasDerivAt_cmul' (1 / 2 : ℝ)
        (hasDerivAt_comp' (hasDerivAt_pow 2 u) (hG₁_deriv (u ^ 2)))).congr_deriv ?_
      dsimp only [h]; rw [max_eq_right (sq_nonneg u), Real.sqrt_sq hu_nn]; ring
    have hii : IntervalIntegrable (fun u : ℝ => u * φ u) volume |R - d| (R + d) :=
      (continuous_id.mul hφ).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH hii]
    dsimp only [H]; rw [sq_abs]; ring
  change S R = (1 / (2 * d * R)) * ∫ u in |R - d|..(R + d), u * φ u
  rw [hu_int]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hR_ne : R ≠ 0 := hR.ne'
  have hd_ne : d ≠ 0 := hd.ne'
  have hsol : S R * (4 * Real.pi * R ^ 2) =
      ((1 / (2 * d * R)) * ((1 / 2 : ℝ) * (G₁ ((R + d) ^ 2) - G₁ ((R - d) ^ 2)))) *
        (4 * Real.pi * R ^ 2) := by
    calc
      S R * (4 * Real.pi * R ^ 2) = 4 * Real.pi * (R ^ 2 * S R) := by ring
      _ = Real.pi * ((R / d) * (G₁ ((R + d) ^ 2) - G₁ ((R - d) ^ 2))) := heq_deriv
      _ = ((1 / (2 * d * R)) * ((1 / 2 : ℝ) * (G₁ ((R + d) ^ 2) - G₁ ((R - d) ^ 2)))) *
            (4 * Real.pi * R ^ 2) := by
        field_simp [hpi_ne, hR_ne, hd_ne]; ring
  exact mul_right_cancel₀ (by positivity : 4 * Real.pi * R ^ 2 ≠ 0) hsol

/-- Primitive of the truncated Coulomb radial integrand `u ↦ u * (max u c)⁻¹` for `c > 0`. -/
noncomputable def truncPrim (c u : ℝ) : ℝ :=
  u + (max 0 (c - u)) ^ 2 / (2 * c)

theorem hasDerivAt_truncPrim {c : ℝ} (hc : 0 < c) (u : ℝ) :
    HasDerivAt (truncPrim c) (u * (max u c)⁻¹) u := by
  rcases lt_trichotomy u c with hlt | rfl | hgt
  · have hev : truncPrim c =ᶠ[𝓝 u] fun v => v + (c - v) ^ 2 / (2 * c) := by
      filter_upwards [Iio_mem_nhds hlt] with v hv
      have hv' : v < c := hv
      dsimp only [truncPrim]
      rw [max_eq_right (by linarith : 0 ≤ c - v)]
    have hsub := ((hasDerivAt_const u c).sub (hasDerivAt_id u)).congr_of_eventuallyEq
      (Eventually.of_forall fun v => rfl : (fun v : ℝ => c - v) =ᶠ[𝓝 u] _)
    have h1 := ((hasDerivAt_id u).add ((hsub.pow 2).div_const (2 * c))).congr_of_eventuallyEq
      (Eventually.of_forall fun v => rfl :
        (fun v : ℝ => v + (c - v) ^ 2 / (2 * c)) =ᶠ[𝓝 u] _)
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [max_eq_right hlt.le]
    field_simp [hc.ne']
    ring
  · -- At u = c:
    have hsq0 : HasDerivAt (fun v : ℝ => (max 0 (u - v)) ^ 2) 0 u := by
      rw [hasDerivAt_iff_tendsto]
      refine squeeze_zero (g := fun v : ℝ => ‖v - u‖) (fun v => by positivity) (fun v => ?_) ?_
      · have hm : max 0 (u - v) ≤ |v - u| := by
          apply max_le (abs_nonneg _)
          rw [abs_sub_comm]
          exact le_abs_self _
        have hsq : (max 0 (u - v)) ^ 2 ≤ ‖v - u‖ ^ 2 := by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (le_max_left _ _) hm 2
        have hnorm : ‖(max 0 (u - v)) ^ 2 - (max 0 (u - u)) ^ 2 - (v - u) • (0 : ℝ)‖ =
            (max 0 (u - v)) ^ 2 := by
          simp [Real.norm_of_nonneg (sq_nonneg _)]
        rw [hnorm]
        by_cases hv : v = u
        · subst hv; simp
        · have hpos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
          calc
            ‖v - u‖⁻¹ * (max 0 (u - v)) ^ 2 ≤ ‖v - u‖⁻¹ * ‖v - u‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = ‖v - u‖ := by field_simp [hpos.ne']
      · have hcont : Continuous (fun v : ℝ => ‖v - u‖) := (continuous_id.sub continuous_const).norm
        simpa using hcont.continuousAt.tendsto (x := u)
    have h1 := (hasDerivAt_id u).add (hsq0.div_const (2 * u))
    refine h1.congr_deriv ?_
    rw [max_self, mul_inv_cancel₀ hc.ne']
    ring
  · have hev : truncPrim c =ᶠ[𝓝 u] fun v => v := by
      filter_upwards [Ioi_mem_nhds hgt] with v hv
      have hv' : c < v := hv
      dsimp only [truncPrim]
      rw [max_eq_left (by linarith : c - v ≤ 0)]
      ring
    have hu_pos : 0 < u := lt_trans hc hgt
    have hd : HasDerivAt (fun v : ℝ => v) (u * (max u c)⁻¹) u := by
      refine (hasDerivAt_id u).congr_deriv ?_
      rw [max_eq_left hgt.le, mul_inv_cancel₀ hu_pos.ne']
    exact hd.congr_of_eventuallyEq hev

/-- Truncated spherical shell potential formula: for `z ≠ 0` in `ℝ³`, `R > 0`, and `c > 0`,
`∫ ω, (max ‖z - R • ω.1‖ c)⁻¹ ∂unitSphereMeasure = (max R ‖z‖)⁻¹ - ((max 0 (c - |R - ‖z‖|))² - (max 0 (c - (R + ‖z‖)))²) / (4 * c * ‖z‖ * R)`. -/
theorem truncated_shell_potential {z : R3} (hz : z ≠ 0) {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    (∫ ω : Metric.sphere (0 : R3) 1, (max ‖z - R • ω.1‖ c)⁻¹ ∂unitSphereMeasure) =
      (max R ‖z‖)⁻¹ -
        ((max 0 (c - |R - ‖z‖|)) ^ 2 - (max 0 (c - (R + ‖z‖))) ^ 2) / (4 * c * ‖z‖ * R) := by
  let d : ℝ := ‖z‖
  have hd : 0 < d := norm_pos_iff.mpr hz
  have hφ_cont : Continuous (fun u : ℝ => (max u c)⁻¹) :=
    (continuous_id.max continuous_const).inv₀ fun u =>
      ne_of_gt (lt_of_lt_of_le hc (le_max_right u c))
  rw [spherical_slice_integral hφ_cont hz hR]
  have hii : IntervalIntegrable (fun u : ℝ => u * (max u c)⁻¹) volume |R - d| (R + d) :=
    (continuous_id.mul hφ_cont).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_truncPrim hc u) hii]
  dsimp only [truncPrim]
  have hmin : (R + d) - |R - d| = 2 * min R d := by
    by_cases hle : R ≤ d
    · rw [abs_of_nonpos (by linarith), min_eq_left hle]; ring
    · have hge : d ≤ R := le_of_not_ge hle
      rw [abs_of_nonneg (by linarith), min_eq_right hge]; ring
  have hmax_min : min R d / (d * R) = (max R d)⁻¹ := by
    by_cases hle : R ≤ d
    · rw [min_eq_left hle, max_eq_right hle]
      field_simp [hR.ne', hd.ne']
    · have hge : d ≤ R := le_of_not_ge hle
      rw [min_eq_right hge, max_eq_left hge]
      field_simp [hR.ne', hd.ne']
  calc
    1 / (2 * d * R) *
        (R + d + max 0 (c - (R + d)) ^ 2 / (2 * c) -
          (|R - d| + max 0 (c - |R - d|) ^ 2 / (2 * c)))
      = ((R + d - |R - d|) / (2 * d * R)) -
          ((max 0 (c - |R - d|) ^ 2 - max 0 (c - (R + d)) ^ 2) / (4 * c * d * R)) := by
        field_simp [hc.ne', hd.ne', hR.ne']
        ring
    _ = (min R d / (d * R)) -
          ((max 0 (c - |R - d|) ^ 2 - max 0 (c - (R + d)) ^ 2) / (4 * c * d * R)) := by
        rw [hmin]
        congr 1
        field_simp [hd.ne', hR.ne']
    _ = (max R d)⁻¹ -
          ((max 0 (c - |R - d|) ^ 2 - max 0 (c - (R + d)) ^ 2) / (4 * c * d * R)) := by
        rw [hmax_min]

private lemma ae_sphere_smul_ne {R : ℝ} (hR : 0 < R) (z : R3) :
    ∀ᵐ ω : Metric.sphere (0 : R3) 1 ∂unitSphereMeasure, R • ω.1 ≠ z := by
  rw [ae_iff]
  simp only [Classical.not_not]
  by_cases hex : ∃ ω₀ : Metric.sphere (0 : R3) 1, R • ω₀.1 = z
  · rcases hex with ⟨ω₀, hω₀⟩
    exact measure_mono_null (fun ω hω => Subtype.ext (smul_right_injective R3 hR.ne' (hω.trans hω₀.symm)))
      (measure_singleton ω₀)
  · have hemp : {ω : Metric.sphere (0 : R3) 1 | R • ω.1 = z} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hex ⟨ω, h⟩
    simp [hemp]

private lemma truncated_shell_potential_le {z : R3} (hz : z ≠ 0) {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    (∫ ω : Metric.sphere (0 : R3) 1, (max ‖z - R • ω.1‖ c)⁻¹ ∂unitSphereMeasure) ≤ (max R ‖z‖)⁻¹ := by
  rw [truncated_shell_potential hz hR hc]
  have habs_le : |R - ‖z‖| ≤ R + ‖z‖ := abs_le.mpr ⟨by linarith [norm_nonneg z], by linarith [norm_nonneg z]⟩
  have hsq_le : max 0 (c - (R + ‖z‖)) ^ 2 ≤ max 0 (c - |R - ‖z‖|) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) 2
  have hdiv_nn : 0 ≤ (max 0 (c - |R - ‖z‖|) ^ 2 - max 0 (c - (R + ‖z‖)) ^ 2) / (4 * c * ‖z‖ * R) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- Integrability of the Coulomb potential `ω ↦ ‖z - R • ω.1‖⁻¹` on the unit sphere `S²`
for all `z : R3` and `R > 0`. -/
theorem newton_shell_integrable (z : R3) {R : ℝ} (hR : 0 < R) :
    Integrable (fun ω : Metric.sphere (0 : R3) 1 => ‖z - R • ω.1‖⁻¹) unitSphereMeasure := by
  by_cases hz : z = 0
  · subst hz
    have hconst : (fun ω : Metric.sphere (0 : R3) 1 => ‖(0 : R3) - R • ω.1‖⁻¹) = fun _ => R⁻¹ := by
      ext ω; simp [norm_smul, abs_of_pos hR, norm_eq_of_mem_sphere ω]
    rw [hconst]; exact integrable_const _
  · refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
    let fn : ℕ → Metric.sphere (0 : R3) 1 → ℝ :=
      fun n ω => (max ‖z - R • ω.1‖ ((n : ℝ) + 1)⁻¹)⁻¹
    have hfn_meas : ∀ n : ℕ, Measurable (fun ω => ENNReal.ofReal (fn n ω)) := fun n => by
      have hnorm : Measurable (fun ω : Metric.sphere (0 : R3) 1 => ‖z - R • ω.1‖) := by fun_prop
      exact ENNReal.measurable_ofReal.comp ((hnorm.max measurable_const).inv)
    have hmono : Monotone (fun n ω => ENNReal.ofReal (fn n ω)) := fun m n hmn ω => by
      apply ENNReal.ofReal_le_ofReal
      have hcn : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      exact inv_anti₀ (lt_of_lt_of_le (by positivity) (le_max_right _ _)) (max_le_max le_rfl hcn)
    have hae_sup : ∀ᵐ ω : Metric.sphere (0 : R3) 1 ∂unitSphereMeasure,
        ENNReal.ofReal (‖z - R • ω.1‖⁻¹) = ⨆ n : ℕ, ENNReal.ofReal (fn n ω) := by
      filter_upwards [ae_sphere_smul_ne hR z] with ω hω
      have hu_pos : 0 < ‖z - R • ω.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω.symm)
      refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (inv_anti₀ hu_pos (le_max_left _ _)))
      obtain ⟨N, hN⟩ := exists_nat_gt ‖z - R • ω.1‖⁻¹
      have hcN : ((N : ℝ) + 1)⁻¹ ≤ ‖z - R • ω.1‖ :=
        (inv_le_comm₀ hu_pos (by positivity)).mp (by linarith)
      exact (by dsimp [fn]; rw [max_eq_left hcN] : ENNReal.ofReal (‖z - R • ω.1‖⁻¹) = ENNReal.ofReal (fn N ω)).le.trans
        (le_iSup (fun n => ENNReal.ofReal (fn n ω)) N)
    rw [lintegral_congr_ae hae_sup, lintegral_iSup hfn_meas hmono]
    have hle_const : (⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (fn n ω) ∂unitSphereMeasure) ≤
        ENNReal.ofReal (max R ‖z‖)⁻¹ := by
      refine iSup_le fun n => ?_
      have hfn_cont : Continuous (fn n) := by
        have hnorm : Continuous (fun ω : Metric.sphere (0 : R3) 1 => ‖z - R • ω.1‖) := by fun_prop
        exact (hnorm.max continuous_const).inv₀ fun ω =>
          ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_right _ _))
      have hfn_int : Integrable (fn n) unitSphereMeasure :=
        hfn_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hfn_int
        (ae_of_all _ fun ω => inv_nonneg.mpr (le_trans (norm_nonneg _) (le_max_left _ _)))]
      exact ENNReal.ofReal_le_ofReal (truncated_shell_potential_le hz hR (by positivity))
    exact lt_of_le_of_lt hle_const ENNReal.ofReal_lt_top

/-- Newton's shell potential formula: for any shell radius `R > 0` and any `z ∈ ℝ³`,
`∫ ω, ‖z - R • ω.1‖⁻¹ ∂unitSphereMeasure = (max ‖z‖ R)⁻¹`. -/
theorem newton_shell_potential (z : R3) {R : ℝ} (hR : 0 < R) :
    (∫ ω : Metric.sphere (0 : R3) 1, ‖z - R • ω.1‖⁻¹ ∂unitSphereMeasure) = (max ‖z‖ R)⁻¹ := by
  by_cases hz : z = 0
  · subst hz
    have hconst : (fun ω : Metric.sphere (0 : R3) 1 => ‖(0 : R3) - R • ω.1‖⁻¹) = fun _ => R⁻¹ := by
      ext ω; simp [norm_smul, abs_of_pos hR, norm_eq_of_mem_sphere ω]
    rw [hconst, integral_const, probReal_univ, one_smul, norm_zero, max_eq_right hR.le]
  · have hd : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let fn : ℕ → Metric.sphere (0 : R3) 1 → ℝ :=
      fun n ω => (max ‖z - R • ω.1‖ ((n : ℝ) + 1)⁻¹)⁻¹
    have hc0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hdct : Tendsto (fun n : ℕ => ∫ ω, fn n ω ∂unitSphereMeasure) atTop
        (𝓝 (∫ ω, ‖z - R • ω.1‖⁻¹ ∂unitSphereMeasure)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω => ‖z - R • ω.1‖⁻¹)
        (fun n => by
          have hnorm : Measurable (fun ω : Metric.sphere (0 : R3) 1 => ‖z - R • ω.1‖) := by fun_prop
          exact (hnorm.max measurable_const).inv.aestronglyMeasurable)
        (newton_shell_integrable z hR)
        (fun n => (ae_sphere_smul_ne hR z).mono fun ω hω => by
          have hu_pos : 0 < ‖z - R • ω.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω.symm)
          rw [Real.norm_of_nonneg (by positivity)]
          exact inv_anti₀ hu_pos (le_max_left _ _))
        ((ae_sphere_smul_ne hR z).mono fun ω hω => by
          have hu_pos : 0 < ‖z - R • ω.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω.symm)
          have hmax : Tendsto (fun n : ℕ => max ‖z - R • ω.1‖ ((n : ℝ) + 1)⁻¹) atTop
              (𝓝 (max ‖z - R • ω.1‖ 0)) := tendsto_const_nhds.max hc0
          rw [max_eq_left hu_pos.le] at hmax
          exact hmax.inv₀ hu_pos.ne')
    have hval_lim : Tendsto (fun n : ℕ => ∫ ω, fn n ω ∂unitSphereMeasure) atTop
        (𝓝 (max ‖z‖ R)⁻¹) := by
      have hlow : Tendsto (fun n : ℕ => (max ‖z‖ R)⁻¹ - ((n : ℝ) + 1)⁻¹ / (4 * ‖z‖ * R)) atTop
          (𝓝 (max ‖z‖ R)⁻¹) := by
        simpa using tendsto_const_nhds.sub (hc0.div_const (4 * ‖z‖ * R))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
        (fun n => by rw [max_comm ‖z‖ R]; exact truncated_shell_potential_le hz hR (by positivity))
      dsimp only [fn]
      rw [truncated_shell_potential hz hR (by positivity), max_comm R ‖z‖]
      have hcn_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      have hsq1 : max 0 (((n : ℝ) + 1)⁻¹ - |R - ‖z‖|) ^ 2 ≤ (((n : ℝ) + 1)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) (max_le hcn_pos.le (by linarith [abs_nonneg (R - ‖z‖)])) 2
      have hdiv_le : (max 0 (((n : ℝ) + 1)⁻¹ - |R - ‖z‖|) ^ 2 -
          max 0 (((n : ℝ) + 1)⁻¹ - (R + ‖z‖)) ^ 2) /
          (4 * ((n : ℝ) + 1)⁻¹ * ‖z‖ * R) ≤ ((n : ℝ) + 1)⁻¹ / (4 * ‖z‖ * R) := by
        calc _ ≤ (((n : ℝ) + 1)⁻¹) ^ 2 / (4 * ((n : ℝ) + 1)⁻¹ * ‖z‖ * R) :=
              div_le_div_of_nonneg_right (by linarith [sq_nonneg (max 0 (((n : ℝ) + 1)⁻¹ - (R + ‖z‖)))]) (by positivity)
          _ = ((n : ℝ) + 1)⁻¹ / (4 * ‖z‖ * R) := by field_simp [hcn_pos.ne', hd.ne', hR.ne']
      linarith
    exact tendsto_nhds_unique hdct hval_lim

/-- Normalized uniform ball density `(4πR³/3)⁻¹ · 1_{‖x‖ ≤ R}` on `ℝ³`. -/
noncomputable def uniformBall (R : ℝ) (x : R3) : ℝ :=
  if ‖x‖ ≤ R then ((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹ else 0

theorem uniformBall_ae_eq_indicator_ball (R : ℝ) :
    uniformBall R =ᵐ[volume]
      Set.indicator (Metric.ball (0 : R3) R) (fun _ => ((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹) := by
  have hdiff : (volume : Measure R3) (Metric.closedBall (0 : R3) R \ Metric.ball (0 : R3) R) = 0 := by
    rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]
  filter_upwards [compl_mem_ae_iff.mpr hdiff] with x hx
  simp only [Set.mem_compl_iff, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
    dist_zero_right, not_and, Classical.not_not] at hx
  unfold uniformBall
  by_cases hle : ‖x‖ ≤ R
  · rw [ite_eq_left hle, Set.indicator_of_mem (Metric.mem_ball.mpr (by simpa using hx hle))]
  · have hnot : x ∉ Metric.ball (0 : R3) R := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    rw [ite_eq_right hle, Set.indicator_of_notMem hnot]

theorem uniformBall_integral {R : ℝ} (hR : 0 < R) :
    (∫ x : R3, uniformBall R x) = 1 := by
  rw [integral_congr_ae (uniformBall_ae_eq_indicator_ball R),
    integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
    MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp [hR.ne', Real.pi_pos.ne']

/-- Integrability of `y ↦ ‖z - y‖⁻¹` on any open ball `Metric.ball x R ⊂ ℝ³`. -/
theorem integrableOn_ball_inv_norm_sub (z x : R3) (R : ℝ) :
    IntegrableOn (fun y : R3 => ‖z - y‖⁻¹) (Metric.ball x R) volume := by
  let M : ℝ := ‖z - x‖ + max 0 R + 1
  have hM : 0 < M := by positivity
  let g : ℝ → ℝ := fun r => if r < M then r⁻¹ else 0
  have hg_int : Integrable (fun u : R3 => g ‖u‖) volume := by
    rw [MeasureTheory.integrable_fun_norm_addHaar]
    have hdim : Module.finrank ℝ R3 - 1 = 2 := by simp
    rw [hdim]
    have hmaj : IntegrableOn (fun r : ℝ => Set.indicator (Set.Ioo (0 : ℝ) M) id r)
        (Set.Ioi (0 : ℝ)) volume := by
      refine ((integrable_indicator_iff measurableSet_Ioo).mpr ?_).integrableOn
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM.le).mp
        (continuous_id.intervalIntegrable 0 M)).mono_set Set.Ioo_subset_Ioc_self
    refine hmaj.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact ((measurable_id : Measurable (id : ℝ → ℝ)).pow_const 2).smul
        (Measurable.ite (measurableSet_lt (measurable_id : Measurable (id : ℝ → ℝ)) measurable_const)
          (measurable_id : Measurable (id : ℝ → ℝ)).inv measurable_const)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      dsimp only [g]
      split_ifs with hlt
      · have hmem_Ioo : r ∈ Set.Ioo (0 : ℝ) M := ⟨hr0, hlt⟩
        rw [Set.indicator_of_mem hmem_Ioo, id_eq, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
        field_simp [hr0.ne']
        exact le_rfl
      · have hnot_Ioo : r ∉ Set.Ioo (0 : ℝ) M := fun h => hlt h.2
        simp [hnot_Ioo]
  have hshift : Integrable (fun y : R3 => g ‖z - y‖) volume :=
    hg_int.comp_sub_left z
  refine hshift.integrableOn.mono'
    ((continuous_const.sub continuous_id).norm.measurable.inv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hlt : ‖z - y‖ < M := by
    have htri : ‖z - y‖ ≤ ‖z - x‖ + ‖y - x‖ := by
      simpa [sub_add_sub_cancel'] using norm_add_le (z - x) (x - y) |> le_trans <| by
        rw [norm_sub_rev x y]
    have hRle : R ≤ max 0 R := le_max_right _ _
    dsimp only [M]
    linarith
  dsimp only [g]
  rw [ite_eq_left hlt, Real.norm_of_nonneg (by positivity)]

/-- Newton's solid-ball potential formula: for `R > 0` and any `z ∈ ℝ³`,
`∫ y, uniformBall R y * ‖z - y‖⁻¹ = if ‖z‖ < R then (3 / (2 * R) - ‖z‖² / (2 * R³)) else ‖z‖⁻¹`. -/
theorem newton_ball_potential {R : ℝ} (hR : 0 < R) (z : R3) :
    (∫ y : R3, uniformBall R y * ‖z - y‖⁻¹) =
      if ‖z‖ < R then (3 / (2 * R) - ‖z‖ ^ 2 / (2 * R ^ 3)) else ‖z‖⁻¹ := by
  have hae : (fun y : R3 => uniformBall R y * ‖z - y‖⁻¹) =ᵐ[volume]
      Set.indicator (Metric.ball (0 : R3) R)
        (fun y : R3 => ((4 / 3 : ℝ) * Real.pi * R ^ 3)⁻¹ * ‖z - y‖⁻¹) := by
    filter_upwards [uniformBall_ae_eq_indicator_ball R] with y hy
    by_cases hmem : y ∈ Metric.ball (0 : R3) R <;> simp [hy, hmem]
  rw [integral_congr_ae hae, integral_indicator measurableSet_ball, integral_const_mul,
    integral_ball_polar_R3 hR.le (integrableOn_ball_inv_norm_sub z 0 R)]
  have hpolar_congr : (∫ r in (0 : ℝ)..R, r ^ 2 *
        ∫ ω : Metric.sphere (0 : R3) 1, ‖z - r • ω.1‖⁻¹ ∂unitSphereMeasure) =
      ∫ r in (0 : ℝ)..R, r ^ 2 * (max ‖z‖ r)⁻¹ := by
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [newton_shell_potential z hr.1]
  rw [hpolar_congr]
  let d : ℝ := ‖z‖
  have hd_nn : 0 ≤ d := norm_nonneg z
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  split_ifs with hlt
  · -- Inside the ball: d < R
    have hcont : ContinuousOn (fun r : ℝ => r ^ 2 * (max d r)⁻¹) (Set.Icc 0 R) := by
      by_cases hd0 : d = 0
      · rw [hd0]
        have heq : Set.EqOn (fun r : ℝ => r) (fun r : ℝ => r ^ 2 * (max 0 r)⁻¹) (Set.Icc 0 R) := by
          intro r hr
          rcases eq_or_lt_of_le hr.1 with rfl | hrpos
          · simp
          · dsimp only; rw [max_eq_right hrpos.le]; field_simp [hrpos.ne']
        exact continuousOn_id.congr heq.symm
      · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
        exact (continuousOn_pow 2).mul
          (((continuous_const.max continuous_id).continuousOn).inv₀ fun r _ =>
            ne_of_gt (lt_of_lt_of_le hd_pos (le_max_left d r)))
    have hii1 : IntervalIntegrable (fun r : ℝ => r ^ 2 * (max d r)⁻¹) volume 0 d :=
      (hcont.mono (Set.Icc_subset_Icc le_rfl hlt.le)).intervalIntegrable_of_Icc hd_nn
    have hii2 : IntervalIntegrable (fun r : ℝ => r ^ 2 * (max d r)⁻¹) volume d R :=
      (hcont.mono (Set.Icc_subset_Icc hd_nn le_rfl)).intervalIntegrable_of_Icc hlt.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hii1 hii2]
    have hint1 : (∫ r in (0 : ℝ)..d, r ^ 2 * (max d r)⁻¹) = d ^ 2 / 3 := by
      rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
      · rw [← hd0]; simp
      · have hcongr1 : (∫ r in (0 : ℝ)..d, r ^ 2 * (max d r)⁻¹) =
            ∫ r in (0 : ℝ)..d, d⁻¹ * r ^ 2 := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le hd_nn]
          intro r hr
          dsimp only
          rw [max_eq_left hr.2]; ring
        rw [hcongr1, intervalIntegral.integral_const_mul, integral_pow]
        field_simp [hd_pos.ne']; ring
    have hint2 : (∫ r in d..R, r ^ 2 * (max d r)⁻¹) = (R ^ 2 - d ^ 2) / 2 := by
      rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
      have hcongr2 : Set.EqOn (fun r : ℝ => r ^ 2 * (max d r)⁻¹) (fun r : ℝ => r) (Set.Ioo d R) := by
        intro r hr
        have hr_pos : 0 < r := lt_of_le_of_lt hd_nn hr.1
        dsimp only
        rw [max_eq_right hr.1.le]
        field_simp [hr_pos.ne']
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr2, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hlt.le, integral_id]
    rw [hint1, hint2]
    change (4 / 3 * Real.pi * R ^ 3)⁻¹ * (4 * Real.pi * (d ^ 2 / 3 + (R ^ 2 - d ^ 2) / 2)) =
      3 / (2 * R) - d ^ 2 / (2 * R ^ 3)
    field_simp [hR.ne', hpi_ne]
    ring
  · -- Outside or on the boundary: R ≤ d
    have hge : R ≤ d := le_of_not_gt hlt
    have hd_pos : 0 < d := lt_of_lt_of_le hR hge
    have hcongr_out : (∫ r in (0 : ℝ)..R, r ^ 2 * (max d r)⁻¹) =
        ∫ r in (0 : ℝ)..R, d⁻¹ * r ^ 2 := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hR.le]
      intro r hr
      dsimp only
      rw [max_eq_left (le_trans hr.2 hge)]; ring
    rw [hcongr_out, intervalIntegral.integral_const_mul, integral_pow]
    dsimp only [d] at hd_pos ⊢
    norm_num
    field_simp [hR.ne', hd_pos.ne', hpi_ne]

/-! ### Marginal and Linearity Lemmas for `NBodyState` and `DirectCoulombBilinear` -/

theorem NBodyState.coulombIntegrable_rho {N : ℕ} {P : Measure (Fin N → R3)} {ρ : R3 → ℝ}
    (h : NBodyState N P ρ) : CoulombIntegrable ρ :=
  coulombIntegrable_of_L1_L43 h.rho_nonneg h.rho_integrable h.rho_l43_integrable

/-- Any measurable set `E ⊂ ℝ³` on which `ρ = 0` `volume`-almost everywhere is avoided by all `N`
particles `P`-almost everywhere. -/
theorem NBodyState.ae_notMem_of_rho_zero {N : ℕ} {P : Measure (Fin N → R3)} {ρ : R3 → ℝ}
    (h : NBodyState N P ρ) {E : Set R3} (hE : MeasurableSet E)
    (hzero : ∀ᵐ x : R3 ∂volume, x ∈ E → ρ x = 0) :
    ∀ᵐ X : Fin N → R3 ∂P, ∀ i : Fin N, X i ∉ E := by
  have : IsProbabilityMeasure P := h.prob
  let f : R3 → ℝ := Set.indicator E (fun _ => (1 : ℝ))
  have hrf_ae : (fun x : R3 => ρ x * f x) =ᵐ[volume] (fun _ : R3 => (0 : ℝ)) := by
    filter_upwards [hzero] with x hx
    by_cases hmem : x ∈ E
    · simp [f, hmem, hx hmem]
    · simp [f, hmem]
  have hrf_int : Integrable (fun x : R3 => ρ x * f x) volume :=
    (integrable_zero _ _ _).congr hrf_ae.symm
  have hf_i : ∀ i : Fin N, Integrable (fun X : Fin N → R3 => f (X i)) P := fun i => by
    have hm : Measurable (fun X : Fin N → R3 => f (X i)) :=
      (measurable_const.indicator hE).comp (measurable_pi_apply i)
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun X => ?_)
    dsimp [f]
    by_cases hmem : X i ∈ E <;> simp [hmem]
  have hsum_P_int : Integrable (fun X : Fin N → R3 => ∑ i : Fin N, f (X i)) P := by
    suffices ∀ s : Finset (Fin N), Integrable (fun X : Fin N → R3 => ∑ i ∈ s, f (X i)) P from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      exact ((hf_i a).add ih).congr (ae_of_all _ fun X => by simp [Finset.sum_insert ha])
  have hint_zero : (∫ X : Fin N → R3, (∑ i : Fin N, f (X i)) ∂P) = 0 := by
    rw [h.marginal_sum f hrf_int, integral_congr_ae hrf_ae, integral_zero]
  have hnn : 0 ≤ᵐ[P] fun X : Fin N → R3 => ∑ i : Fin N, f (X i) :=
    ae_of_all _ fun X => Finset.sum_nonneg fun i _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hae0 : (fun X : Fin N → R3 => ∑ i : Fin N, f (X i)) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hsum_P_int).mp hint_zero
  filter_upwards [hae0] with X hX i hi
  have hpos : (1 : ℝ) ≤ ∑ j : Fin N, f (X j) := by
    calc
      (1 : ℝ) = f (X i) := by simp [f, hi]
      _ ≤ ∑ j : Fin N, f (X j) :=
        Finset.single_le_sum (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Finset.mem_univ i)
  change (∑ j : Fin N, f (X j)) = 0 at hX
  linarith

/-- `P`-almost surely, every particle `X i` lies in `{x | 0 < ρ x}` and agrees with the measurable
representative `h.rho_integrable.aestronglyMeasurable.mk ρ`. -/
theorem NBodyState.ae_rho_pos_and_eq_mk {N : ℕ} {P : Measure (Fin N → R3)} {ρ : R3 → ℝ}
    (h : NBodyState N P ρ) :
    let ρ_mk := h.rho_integrable.aestronglyMeasurable.mk ρ
    ∀ᵐ X : Fin N → R3 ∂P, ∀ i : Fin N, 0 < ρ (X i) ∧ ρ (X i) = ρ_mk (X i) := by
  intro ρ_mk
  have hmk_meas : Measurable ρ_mk := h.rho_integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmk_ae : ρ =ᵐ[volume] ρ_mk := h.rho_integrable.aestronglyMeasurable.ae_eq_mk
  let Nset : Set R3 := toMeasurable volume {x : R3 | ρ x ≠ ρ_mk x}
  have hN_meas : MeasurableSet Nset := measurableSet_toMeasurable _ _
  have hN_zero : volume Nset = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hmk_ae
  let E : Set R3 := {x : R3 | ρ_mk x ≤ 0} ∪ Nset
  have hE_meas : MeasurableSet E := (measurableSet_le hmk_meas measurable_const).union hN_meas
  have hE_zero : ∀ᵐ x : R3 ∂volume, x ∈ E → ρ x = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr hN_zero] with x hxN hxE
    have hxeq : ρ x = ρ_mk x := by
      by_contra hne
      exact hxN (subset_toMeasurable volume {y : R3 | ρ y ≠ ρ_mk y} hne)
    rcases hxE with hle | hmemN
    · exact le_antisymm (hxeq.trans_le hle) (h.rho_nonneg x)
    · exact False.elim (hxN hmemN)
  filter_upwards [h.ae_notMem_of_rho_zero hE_meas hE_zero] with X hX i
  have hnot : X i ∉ E := hX i
  simp only [E, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  have heq : ρ (X i) = ρ_mk (X i) := by
    by_contra hne
    exact hnot.2 (subset_toMeasurable volume {y : R3 | ρ y ≠ ρ_mk y} hne)
  exact ⟨heq.symm ▸ hnot.1, heq⟩

theorem NBodyState.ae_all_pair_ne {N : ℕ} {P : Measure (Fin N → R3)} {ρ : R3 → ℝ}
    (h : NBodyState N P ρ) :
    ∀ᵐ X : Fin N → R3 ∂P, ∀ i j : Fin N, i ≠ j → X i ≠ X j := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases hij : i = j
  · subst hij
    exact ae_of_all _ fun _ hne => False.elim (hne rfl)
  · exact (h.pair_ne_ae i j hij).mono fun _ hX _ => hX

theorem DirectCoulombBilinear_const_mul_left {f g : R3 → ℝ} (c : ℝ) :
    DirectCoulombBilinear (fun x => c * f x) g = c * DirectCoulombBilinear f g := by
  unfold DirectCoulombBilinear
  have hrew : (fun p : R3 × R3 => c * f p.1 * g p.2 * ‖p.1 - p.2‖⁻¹) =
      fun p : R3 × R3 => c * (f p.1 * g p.2 * ‖p.1 - p.2‖⁻¹) := by
    ext p; ring
  rw [hrew, integral_const_mul]
  ring

theorem DirectCoulombBilinear_const_mul_right {f g : R3 → ℝ} (c : ℝ) :
    DirectCoulombBilinear f (fun y => c * g y) = c * DirectCoulombBilinear f g := by
  unfold DirectCoulombBilinear
  have hrew : (fun p : R3 × R3 => f p.1 * (c * g p.2) * ‖p.1 - p.2‖⁻¹) =
      fun p : R3 × R3 => c * (f p.1 * g p.2 * ‖p.1 - p.2‖⁻¹) := by
    ext p; ring
  rw [hrew, integral_const_mul]
  ring

end LiebOxford
