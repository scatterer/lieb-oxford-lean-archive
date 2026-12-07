import LO_T2_Statement
import LO_C0_Z_Setup
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gaussian Jitter Calculus and Pair-Kernel Helpers for Lemma 0d

Proves:
- Exact 3D Gaussian normalization (`gaussian_R3_integral`, `jitterGaussian_integral`);
- Product Gaussian noise probability measure, density representation, and 1- and 2-coordinate
  marginals (`jitterNoise_prob`, `jitterNoise_eq_withDensity`, `jitterNoise_map_coord`,
  `jitterNoise_map_pair`);
- All-order coordinate-free Wick-monomial Fréchet derivative bounds for the 3D Gaussian and
  `jitterGaussian ε` (`rpow_exp_le_jitterMomentBound`, `iteratedFDeriv_jitterGaussian_le`);
- Real-analyticity (`ContDiff ℝ ⊤`) of Laplace integrals via explicit power series
  (`contDiff_top_laplace_integral`) and all-order differentiation under convolution
  (`iteratedFDeriv_conv`);
- Exact two-Gaussian difference convolution and Newton-shell pair-kernel monotonicity and
  `ε ↓ 0` limit (`jitterGaussian_self_conv`, `jitterPairKernel_le`, `jitterPairKernel_tendsto`).
-/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped BigOperators NNReal ENNReal Topology
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

namespace LiebOxford.Blueprint.T2.A

noncomputable section

/-! ### 1. Exact 3D Gaussian Normalization -/

theorem gaussian_R3_integral {b : ℝ} (hb : 0 < b) :
    (∫ z : R3, Real.exp (-(b * ‖z‖ ^ 2))) = (Real.pi / b) ^ (3 / 2 : ℝ) := by
  have hint : Integrable (fun z : R3 => Real.exp (-(b * ‖z‖ ^ 2))) volume :=
    integrable_gaussian_R3 hb
  rw [N.integral_polar_center_R3 hint (0 : R3)]
  have hrad_eq : EqOn (fun r => r ^ 2 * ∫ ω : Metric.sphere (0 : R3) 1,
      Real.exp (-(b * ‖(0 : R3) + r • (ω : R3)‖ ^ 2)) ∂unitSphereMeasure)
      (fun r => r ^ 2 * Real.exp (-b * r ^ 2)) (Ioi 0) := by
    intro r hr
    have hconst (ω : Metric.sphere (0 : R3) 1) :
        Real.exp (-(b * ‖(0 : R3) + r • (ω : R3)‖ ^ 2)) = Real.exp (-b * r ^ 2) := by
      rw [zero_add, norm_smul, Real.norm_of_nonneg hr.out.le, norm_eq_of_mem_sphere ω, mul_one]
      congr 1; ring
    simp_rw [hconst]
    rw [integral_const, probReal_univ, one_smul]
  rw [setIntegral_congr_fun measurableSet_Ioi hrad_eq]
  have hint2 : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-b * r ^ 2)) (Ioi 0) volume := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
    refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
    norm_cast
  have hint0 : IntegrableOn (fun r : ℝ => Real.exp (-b * r ^ 2)) (Ioi 0) volume :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hb)
  have hlim2 : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, r ^ 2 * Real.exp (-b * r ^ 2))
      atTop (𝓝 (∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-b * r ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint2 tendsto_id
  have hlim0 : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, Real.exp (-b * r ^ 2))
      atTop (𝓝 (∫ r in Ioi (0 : ℝ), Real.exp (-b * r ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint0 tendsto_id
  have htail : Tendsto (fun R : ℝ => R * Real.exp (-b * R ^ 2)) atTop (𝓝 0) := by
    have h1 : ∀ᶠ R : ℝ in atTop, ‖R * Real.exp (-b * R ^ 2)‖ ≤ (b * R)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Real.norm_of_nonneg (mul_nonneg hR.le (Real.exp_pos _).le),
        show -b * R ^ 2 = -(b * R ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      have hexp : b * R ^ 2 ≤ Real.exp (b * R ^ 2) := (Real.add_one_le_exp _).trans' (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (mul_pos hb hR).le)
      have hlhs : (b * R)⁻¹ * (b * R ^ 2) = R := by field_simp [hb.ne', hR.ne']
      linarith
    have hinv : Tendsto (fun R : ℝ => (b * R)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hb)
    exact squeeze_zero_norm' h1 hinv
  have hibp (R : ℝ) : (∫ r in (0 : ℝ)..R, r ^ 2 * Real.exp (-b * r ^ 2)) =
      (1 / (2 * b)) * (∫ r in (0 : ℝ)..R, Real.exp (-b * r ^ 2)) -
        (1 / (2 * b)) * (R * Real.exp (-b * R ^ 2)) := by
    let F : ℝ → ℝ := fun r => -(1 / (2 * b)) * r * Real.exp (-b * r ^ 2)
    have hF (r : ℝ) : HasDerivAt F
        (r ^ 2 * Real.exp (-b * r ^ 2) - (1 / (2 * b)) * Real.exp (-b * r ^ 2)) r := by
      have h1 : HasDerivAt (fun t => -(1 / (2 * b)) * t) (-(1 / (2 * b))) r :=
        ((hasDerivAt_id r).const_mul (-(1 / (2 * b)))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t => Real.exp (-b * t ^ 2))
          ((-2 * b * r) * Real.exp (-b * r ^ 2)) r := by
        have hsq : HasDerivAt (fun t => -b * t ^ 2) (-2 * b * r) r := by
          have := ((hasDerivAt_pow 2 r).const_mul (-b))
          exact (this.congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_deriv (by simp; ring)
        exact (hsq.exp.congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_deriv (by ring)
      exact ((h1.mul h2).congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_deriv (by
        field_simp [hb.ne']; ring)
    have hcont1 : Continuous (fun r : ℝ => r ^ 2 * Real.exp (-b * r ^ 2)) := by fun_prop
    have hcont2 : Continuous (fun r : ℝ => (1 / (2 * b)) * Real.exp (-b * r ^ 2)) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hF r)
      ((hcont1.sub hcont2).intervalIntegrable 0 R)
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 R) (hcont2.intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul] at hftc
    dsimp [F] at hftc
    simp only [mul_zero, zero_mul, sub_zero] at hftc
    linarith
  have hlim_rhs : Tendsto (fun R : ℝ =>
      (1 / (2 * b)) * (∫ r in (0 : ℝ)..R, Real.exp (-b * r ^ 2)) -
        (1 / (2 * b)) * (R * Real.exp (-b * R ^ 2)))
      atTop (𝓝 ((1 / (2 * b)) * (∫ r in Ioi (0 : ℝ), Real.exp (-b * r ^ 2)))) := by
    simpa only [mul_zero, sub_zero] using (hlim0.const_mul (1 / (2 * b))).sub (htail.const_mul (1 / (2 * b)))
  have hval : (∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-b * r ^ 2)) =
      (1 / (2 * b)) * (Real.sqrt Real.pi / (2 * Real.sqrt b)) := by
    have heq := tendsto_nhds_unique (hlim2.congr hibp) hlim_rhs
    rw [heq, integral_gaussian_Ioi b, Real.sqrt_div Real.pi_pos.le]
    ring
  rw [hval]
  have hpb : 0 < Real.pi / b := div_pos Real.pi_pos hb
  have hrpow : (Real.pi / b) ^ (3 / 2 : ℝ) = (Real.pi / b) * Real.sqrt (Real.pi / b) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpb, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hrpow, Real.sqrt_div Real.pi_pos.le]
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  field_simp [hb.ne', hsb]
  ring

theorem jitterGaussian_pos {ε : ℝ} (hε : 0 < ε) (z : R3) : 0 < jitterGaussian ε z := by
  rw [jitterGaussian, ite_eq_left hε]
  positivity

theorem jitterGaussian_nonneg (ε : ℝ) (z : R3) : 0 ≤ jitterGaussian ε z := by
  unfold jitterGaussian
  split_ifs with hε
  · positivity
  · exact le_rfl

theorem jitterGaussian_contDiff (ε : ℝ) : ContDiff ℝ ⊤ (jitterGaussian ε) := by
  unfold jitterGaussian
  split_ifs with hε
  · exact contDiff_const.mul ((((contDiff_id.norm_sq ℝ).neg).div_const (2 * ε ^ 2)).exp)
  · exact contDiff_const

theorem jitterGaussian_integrable (ε : ℝ) : Integrable (jitterGaussian ε) volume := by
  unfold jitterGaussian
  split_ifs with hε
  · have h1 := integrable_gaussian_R3 (b := (2 * ε ^ 2)⁻¹) (by positivity)
    have h2 : Integrable (fun z : R3 => Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2))) volume := by
      refine h1.congr (ae_of_all _ fun z => ?_)
      dsimp only
      congr 1
      rw [div_eq_mul_inv]
      ring
    exact h2.const_mul _
  · exact integrable_zero _ _ _

theorem jitterGaussian_integral {ε : ℝ} (hε : 0 < ε) :
    (∫ z : R3, jitterGaussian ε z) = 1 := by
  unfold jitterGaussian
  simp_rw [ite_eq_left hε]
  rw [integral_const_mul]
  have h1 : (∫ z : R3, Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2))) = (2 * Real.pi * ε ^ 2) ^ (3 / 2 : ℝ) := by
    have heq : (fun z : R3 => Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2))) =
        fun z => Real.exp (-((2 * ε ^ 2)⁻¹ * ‖z‖ ^ 2)) := by
      funext z; congr 1; ring
    rw [heq, gaussian_R3_integral (by positivity), div_inv_eq_mul]
    congr 1; ring
  rw [h1, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi * ε ^ 2)]
  norm_num

/-! ### 2. Product Gaussian Noise Measure and Marginals -/

private theorem jitterGaussMeasure_prob {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure ((volume : Measure R3).withDensity (fun z => ENNReal.ofReal (jitterGaussian ε z))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (jitterGaussian_integrable ε)
      (ae_of_all _ (jitterGaussian_nonneg ε)),
    jitterGaussian_integral hε, ENNReal.ofReal_one]

theorem jitterNoise_prob (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (jitterNoise N ε) := by
  have : ∀ _ : Fin N, IsProbabilityMeasure
      ((volume : Measure R3).withDensity (fun z => ENNReal.ofReal (jitterGaussian ε z))) :=
    fun _ => jitterGaussMeasure_prob hε
  unfold jitterNoise
  infer_instance

private theorem pi_withDensity_eq {N : ℕ} (f : Fin N → R3 → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hfin : ∀ i, (∫⁻ z, f i z) ≠ ⊤) :
    Measure.pi (fun i : Fin N => (volume : Measure R3).withDensity (f i)) =
      (Measure.pi (fun _ : Fin N => (volume : Measure R3))).withDensity (fun Z => ∏ i : Fin N, f i (Z i)) := by
  induction N with
  | zero =>
    ext E hE
    rw [withDensity_apply _ hE]
    have h1 : (fun Z : Fin 0 → R3 => ∏ i : Fin 0, f i (Z i)) = fun _ => 1 := by
      funext Z; simp
    rw [h1, setLIntegral_one]
    have hmeq : Measure.pi (fun i : Fin 0 => (volume : Measure R3).withDensity (f i)) =
        Measure.pi (fun _ : Fin 0 => (volume : Measure R3)) := by
      have : ∀ i : Fin 0, SigmaFinite ((volume : Measure R3).withDensity (f i)) := fun i => i.elim0
      refine Measure.pi_eq fun s _ => ?_
      simp
    rw [hmeq]
  | succ n ih =>
    have : ∀ i : Fin (n + 1), SigmaFinite ((volume : Measure R3).withDensity (f i)) := fun i => by
      have : IsFiniteMeasure ((volume : Measure R3).withDensity (f i)) := by
        constructor; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact (hfin i).lt_top
      infer_instance
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => R3) 0
    have hmp1 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun i : Fin (n + 1) => (volume : Measure R3).withDensity (f i)) 0
    have hmp2 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (volume : Measure R3)) 0
    have hih := ih (fun i => f i.succ) (fun i => hf i.succ) (fun i => hfin i.succ)
    ext E hE
    have hpre : e ⁻¹' (e.symm ⁻¹' E) = E := by ext Z; simp
    -- Compute both sides via e : (Fin (n+1) → R3) ≃ᵐ R3 × (Fin n → R3).
    have hL : Measure.pi (fun i : Fin (n + 1) => (volume : Measure R3).withDensity (f i)) E =
        (((volume : Measure R3).withDensity (f 0)).prod
          (Measure.pi (fun j : Fin n => (volume : Measure R3).withDensity (f (Fin.succAbove 0 j))))) (e.symm ⁻¹' E) := by
      rw [← hmp1.map_eq, Measure.map_apply e.measurable (e.symm.measurable hE), hpre]
    simp_rw [Fin.succAbove_zero] at hL
    rw [hL, hih, withDensity_apply _ hE]
    have hprod_wd :
        (((volume : Measure R3).withDensity (f 0)).prod
          ((Measure.pi (fun _ : Fin n => (volume : Measure R3))).withDensity
            (fun Z => ∏ i : Fin n, f i.succ (Z i)))) (e.symm ⁻¹' E) =
        ∫⁻ p in e.symm ⁻¹' E, f 0 p.1 * (∏ i : Fin n, f i.succ (p.2 i))
          ∂((volume : Measure R3).prod (Measure.pi (fun _ : Fin n => (volume : Measure R3)))) := by
      have hmeas_sec : Measurable (fun x : R3 =>
          ((Measure.pi (fun _ : Fin n => (volume : Measure R3))).withDensity
            (fun Z => ∏ i : Fin n, f i.succ (Z i))) (Prod.mk x ⁻¹' (e.symm ⁻¹' E))) := by
        have heq : (fun x : R3 =>
            ((Measure.pi (fun _ : Fin n => (volume : Measure R3))).withDensity
              (fun Z => ∏ i : Fin n, f i.succ (Z i))) (Prod.mk x ⁻¹' (e.symm ⁻¹' E))) =
            fun x => ∫⁻ y, (e.symm ⁻¹' E).indicator
              (fun p : R3 × (Fin n → R3) => ∏ i : Fin n, f i.succ (p.2 i)) (x, y)
              ∂(Measure.pi (fun _ : Fin n => (volume : Measure R3))) := by
          funext x
          rw [withDensity_apply _ (measurable_prodMk_left (e.symm.measurable hE)),
            ← lintegral_indicator (measurable_prodMk_left (e.symm.measurable hE))]
          refine lintegral_congr fun y => ?_
          by_cases hxy : (x, y) ∈ e.symm ⁻¹' E
          · have hy : y ∈ Prod.mk x ⁻¹' (e.symm ⁻¹' E) := hxy
            simp [hxy, hy]
          · have hy : y ∉ Prod.mk x ⁻¹' (e.symm ⁻¹' E) := hxy
            simp [hxy, hy]
        rw [heq]
        exact ((Finset.measurable_prod _ fun i _ => (hf i.succ).comp
          ((measurable_pi_apply i).comp measurable_snd)).indicator
          (e.symm.measurable hE)).lintegral_prod_right'
      have hF_m : Measurable (fun p : R3 × (Fin n → R3) =>
          (e.symm ⁻¹' E).indicator (fun p : R3 × (Fin n → R3) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) p) :=
        (((hf 0).comp measurable_fst).mul
          (Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun i _ =>
            (hf i.succ).comp ((measurable_pi_apply i).comp measurable_snd))).indicator (e.symm.measurable hE)
      rw [Measure.prod_apply (e.symm.measurable hE),
        lintegral_withDensity_eq_lintegral_mul _ (hf 0) hmeas_sec,
        ← lintegral_indicator (e.symm.measurable hE),
        lintegral_prod _ hF_m.aemeasurable]
      refine lintegral_congr fun x => ?_
      dsimp only [Pi.mul_apply]
      have hsec_m : Measurable (fun a : Fin n → R3 =>
          (Prod.mk x ⁻¹' (e.symm ⁻¹' E)).indicator (fun a : Fin n → R3 => ∏ i : Fin n, f i.succ (a i)) a) :=
        (Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun i _ =>
          (hf i.succ).comp (measurable_pi_apply i)).indicator (measurable_prodMk_left (e.symm.measurable hE))
      rw [withDensity_apply _ (measurable_prodMk_left (e.symm.measurable hE)),
        ← lintegral_indicator (measurable_prodMk_left (e.symm.measurable hE)),
        ← lintegral_const_mul _ hsec_m]
      refine lintegral_congr fun y => ?_
      by_cases hxy : (x, y) ∈ e.symm ⁻¹' E
      · have hy : y ∈ Prod.mk x ⁻¹' (e.symm ⁻¹' E) := hxy
        simp [hxy, hy]
      · have hy : y ∉ Prod.mk x ⁻¹' (e.symm ⁻¹' E) := hxy
        simp [hxy, hy]
    rw [hprod_wd]
    have hcomp := hmp2.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p : R3 × (Fin n → R3) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) (e.symm ⁻¹' E)
    rw [hpre] at hcomp
    rw [← hcomp]
    refine setLIntegral_congr_fun hE fun Z _ => ?_
    change f 0 (Z 0) * (∏ i : Fin n, f i.succ (Z i.succ)) = ∏ i : Fin (n + 1), f i (Z i)
    rw [Fin.prod_univ_succ]

theorem jitterNoise_eq_withDensity (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    jitterNoise N ε =
      (Measure.pi (fun _ : Fin N => (volume : Measure R3))).withDensity
        (fun Z => ENNReal.ofReal (∏ i : Fin N, jitterGaussian ε (Z i))) := by
  unfold jitterNoise
  rw [pi_withDensity_eq (fun _ z => ENNReal.ofReal (jitterGaussian ε z))
    (fun _ => (jitterGaussian_contDiff ε).continuous.measurable.ennreal_ofReal)
    (fun _ => by
      rw [← ofReal_integral_eq_lintegral_ofReal (jitterGaussian_integrable ε)
        (ae_of_all _ (jitterGaussian_nonneg ε)), jitterGaussian_integral hε, ENNReal.ofReal_one]
      exact ENNReal.one_ne_top)]
  refine withDensity_congr_ae (ae_of_all _ fun Z => ?_)
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ => jitterGaussian_nonneg ε (Z i)).symm

theorem jitterNoise_map_coord {N : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    Measure.map (fun Z : Config N => Z i) (jitterNoise N ε) =
      (volume : Measure R3).withDensity (fun z => ENNReal.ofReal (jitterGaussian ε z)) := by
  let μ := (volume : Measure R3).withDensity (fun z => ENNReal.ofReal (jitterGaussian ε z))
  have : IsProbabilityMeasure μ := jitterGaussMeasure_prob hε
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  let S : Fin N → Set R3 := fun k => if k = i then s else univ
  have hpre : (fun Z : Config N => Z i) ⁻¹' s = Set.univ.pi S := by
    ext Z
    simp only [mem_preimage, mem_univ_pi, S]
    exact ⟨fun h k => by split_ifs with hk; rwa [hk]; trivial, fun h => by simpa using h i⟩
  rw [hpre]
  unfold jitterNoise
  change Measure.pi (fun _ : Fin N => μ) (Set.univ.pi S) = μ s
  rw [Measure.pi_pi, Finset.prod_eq_single i]
  · simp [S]
  · intro k _ hki; simp [S, hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem jitterNoise_map_pair {N : ℕ} {ε : ℝ} (hε : 0 < ε) {i j : Fin N} (hij : i ≠ j) :
    Measure.map (fun Z : Config N => (Z i, Z j)) (jitterNoise N ε) =
      ((volume : Measure R3).withDensity (fun z => ENNReal.ofReal (jitterGaussian ε z))).prod
        ((volume : Measure R3).withDensity (fun z => ENNReal.ofReal (jitterGaussian ε z))) := by
  let μ := (volume : Measure R3).withDensity (fun z => ENNReal.ofReal (jitterGaussian ε z))
  have : IsProbabilityMeasure μ := jitterGaussMeasure_prob hε
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht)]
  let S : Fin N → Set R3 := fun k => if k = i then s else if k = j then t else univ
  have hpre : (fun Z : Config N => (Z i, Z j)) ⁻¹' (s ×ˢ t) = Set.univ.pi S := by
    ext Z
    simp only [mem_preimage, mem_prod, mem_univ_pi, S]
    constructor
    · intro ⟨hi, hj⟩ k
      split_ifs with h1 h2
      · rwa [h1]
      · rwa [h2]
      · trivial
    · intro h
      have hi := h i; simp only [ite_true] at hi
      have hj := h j; simp only [ite_eq_right hij.symm, ite_true] at hj
      exact ⟨hi, hj⟩
  rw [hpre]
  unfold jitterNoise
  change Measure.pi (fun _ : Fin N => μ) (Set.univ.pi S) = μ s * μ t
  rw [Measure.pi_pi]
  have hprod : (∏ k : Fin N, μ (S k)) = μ (S i) * μ (S j) := by
    have hrest : ∀ k ∈ (Finset.univ : Finset (Fin N)), k ∉ ({i, j} : Finset (Fin N)) → μ (S k) = 1 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp only [S, ite_eq_right hk.1, ite_eq_right hk.2, measure_univ]
    rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin N))) hrest,
      Finset.prod_pair hij]
  rw [hprod]
  simp only [S, ite_true, ite_eq_right hij.symm]

/-! ### 3. Gaussian Moment Bound and Coordinate-Free Wick-Monomial Derivative Bounds -/

theorem rpow_exp_le_jitterMomentBound (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ j * Real.exp (-r ^ 2 / 4) ≤ jitterMomentBound j := by
  cases j with
  | zero =>
    simp only [jitterMomentBound, pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  | succ k =>
    let n : ℕ := k + 1
    have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le k)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hfac_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have hrn_exp : r ^ n * Real.exp (-r ^ 2 / 4) ≤ (2 * (n : ℝ)) ^ n := by
      by_cases hle : r ≤ 2 * (n : ℝ)
      · calc r ^ n * Real.exp (-r ^ 2 / 4)
            ≤ (2 * (n : ℝ)) ^ n * 1 :=
              mul_le_mul (pow_le_pow_left₀ hr hle n)
                (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])) (Real.exp_pos _).le (by positivity)
          _ = (2 * (n : ℝ)) ^ n := mul_one _
      · push Not at hle
        have hexp := Real.pow_div_factorial_le_exp (r ^ 2 / 4) (by positivity) n
        rw [show -r ^ 2 / 4 = -(r ^ 2 / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _)]
        have hstep1 : r ^ n ≤ (2 * (n : ℝ)) ^ n * ((r ^ 2 / 4) ^ n / (n.factorial : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < (n.factorial : ℝ))]
          have h2n_le : (2 * (n : ℝ)) ^ n ≤ r ^ n := pow_le_pow_left₀ (by positivity) hle.le n
          have h4n : (4 : ℝ) ^ n * (n.factorial : ℝ) ≤ (2 * (n : ℝ)) ^ n * (2 * (n : ℝ)) ^ n := by
            have h1 : (2 * (n : ℝ)) ^ n * (2 * (n : ℝ)) ^ n = (4 : ℝ) ^ n * (n : ℝ) ^ n * (n : ℝ) ^ n := by
              rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
            have hn1r : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hn1)
            rw [h1]
            have h2 : (4 : ℝ) ^ n * (n.factorial : ℝ) ≤ (4 : ℝ) ^ n * (n : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left hfac_le (by positivity)
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n, pow_nonneg hn_pos.le n]
          have h4n' : (4 : ℝ) ^ n * (n.factorial : ℝ) ≤ (2 * (n : ℝ)) ^ n * r ^ n :=
            h4n.trans (mul_le_mul_of_nonneg_left h2n_le (by positivity))
          have hr2n : (r ^ 2 / 4) ^ n = r ^ n * r ^ n / (4 : ℝ) ^ n := by
            rw [div_pow, ← pow_mul, show 2 * n = n + n by ring, pow_add]
          rw [hr2n, mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ n)]
          calc r ^ n * (n.factorial : ℝ) * (4 : ℝ) ^ n
              = r ^ n * ((4 : ℝ) ^ n * (n.factorial : ℝ)) := by ring
            _ ≤ r ^ n * ((2 * (n : ℝ)) ^ n * r ^ n) :=
                mul_le_mul_of_nonneg_left h4n' (pow_nonneg hr n)
            _ = (2 * (n : ℝ)) ^ n * (r ^ n * r ^ n) := by ring
        exact hstep1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    dsimp only [jitterMomentBound]
    rw [show ((k : ℝ) + 1) = (n : ℝ) by simp [n]]
    by_cases hr1 : r ≤ 1
    · have hp : (1 + r) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      have he : Real.exp (-r ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
      calc (1 + r) ^ n * Real.exp (-r ^ 2 / 4)
          ≤ (2 : ℝ) ^ n * 1 := mul_le_mul hp he (Real.exp_pos _).le (by positivity)
        _ ≤ (2 : ℝ) ^ n * (1 + (2 * (n : ℝ)) ^ n) := by
            nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)) n,
              pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    · push Not at hr1
      have hp : (1 + r) ^ n ≤ (2 * r) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      calc (1 + r) ^ n * Real.exp (-r ^ 2 / 4)
          ≤ (2 * r) ^ n * Real.exp (-r ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = (2 : ℝ) ^ n * (r ^ n * Real.exp (-r ^ 2 / 4)) := by rw [mul_pow]; ring
        _ ≤ (2 : ℝ) ^ n * (2 * (n : ℝ)) ^ n := mul_le_mul_of_nonneg_left hrn_exp (by positivity)
        _ ≤ (2 : ℝ) ^ n * (1 + (2 * (n : ℝ)) ^ n) := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]

private def unitGauss (u : R3) : ℝ := Real.exp (-‖u‖ ^ 2 / 2)

private lemma unitGauss_contDiff : ContDiff ℝ ⊤ unitGauss :=
  (((contDiff_id.norm_sq ℝ).neg).div_const 2).exp

private lemma unitGauss_line_deriv (u v : R3) :
    HasDerivAt (fun s : ℝ => unitGauss (u + s • v)) (-inner ℝ u v * unitGauss u) 0 := by
  have hline : HasDerivAt (fun s : ℝ => u + s • v) v 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u).congr_deriv (one_smul ℝ v)
  have hsq : HasFDerivAt (fun z : R3 => -‖z‖ ^ 2 / 2) (innerSL ℝ (-u)) u := by
    have h1 : HasFDerivAt (fun z : R3 => -(1 / 2 : ℝ) * ‖z‖ ^ 2)
        (-(1 / 2 : ℝ) • (2 • innerSL ℝ u)) u :=
      (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (-(1 / 2 : ℝ))
    have h2 : HasFDerivAt (fun z : R3 => -‖z‖ ^ 2 / 2) (-(1 / 2 : ℝ) • (2 • innerSL ℝ u)) u :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by ring)
    refine h2.congr_fderiv ?_
    ext w; simp
  have hsq_exp : HasFDerivAt (fun z : R3 => Real.exp (-‖z‖ ^ 2 / 2))
      (Real.exp (-‖u‖ ^ 2 / 2) • innerSL ℝ (-u)) (u + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hsq.exp
  have hcomp := hsq_exp.comp_hasDerivAt (0 : ℝ) hline
  exact (hcomp.congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_deriv (by simp [unitGauss]; ring)

private def evalWick (t : ℝ × List R3) (u : R3) : ℝ :=
  t.1 * (t.2.map (fun w => inner ℝ u w)).prod

private def derivPair (v : R3) (α : ℝ) : List R3 → List (ℝ × List R3)
  | [] => []
  | w :: ws => (α * inner ℝ v w, ws) :: (derivPair v α ws).map (fun p => (p.1, w :: p.2))

private lemma derivPair_length (v : R3) (α : ℝ) (ws : List R3) :
    (derivPair v α ws).length = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [derivPair, ih]

private lemma derivPair_bounds (v : R3) (α : ℝ) (ws : List R3) :
    ∀ p ∈ derivPair v α ws,
      p.2.length + 1 = ws.length ∧
      |p.1| * (p.2.map norm).prod ≤ |α| * ‖v‖ * (ws.map norm).prod := by
  induction ws with
  | nil => intro p hp; simp [derivPair] at hp
  | cons w ws ih =>
    intro p hp
    simp only [derivPair, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · refine ⟨rfl, ?_⟩
      simp only [List.map_cons, List.prod_cons, abs_mul]
      have hvw : |inner ℝ v w| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
      have hprod_nn : 0 ≤ (ws.map norm).prod := List.prod_nonneg (by simp [norm_nonneg])
      calc |α| * |inner ℝ v w| * (ws.map norm).prod
          ≤ |α| * (‖v‖ * ‖w‖) * (ws.map norm).prod :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvw (abs_nonneg _)) hprod_nn
        _ = |α| * ‖v‖ * (‖w‖ * (ws.map norm).prod) := by ring
    · obtain ⟨hlen, hbd⟩ := ih q hq
      refine ⟨by simp [hlen], ?_⟩
      simp only [List.map_cons, List.prod_cons]
      calc |q.1| * (‖w‖ * (q.2.map norm).prod)
          = ‖w‖ * (|q.1| * (q.2.map norm).prod) := by ring
        _ ≤ ‖w‖ * (|α| * ‖v‖ * (ws.map norm).prod) := mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
        _ = |α| * ‖v‖ * (‖w‖ * (ws.map norm).prod) := by ring

private lemma derivPair_hasDerivAt (u v : R3) (α : ℝ) (ws : List R3) :
    HasDerivAt (fun s : ℝ => evalWick (α, ws) (u + s • v))
      (((derivPair v α ws).map (fun p => evalWick p u)).sum) 0 := by
  induction ws with
  | nil =>
    simpa only [evalWick, derivPair, List.map_nil, List.prod_nil, List.sum_nil, mul_one] using
      hasDerivAt_const (0 : ℝ) α
  | cons w ws ih =>
    have hhead : HasDerivAt (fun s : ℝ => inner ℝ (u + s • v) w) (inner ℝ v w) 0 := by
      have heq : (fun s : ℝ => inner ℝ (u + s • v) w) = fun s => inner ℝ u w + s * inner ℝ v w := by
        funext s; rw [inner_add_left, real_inner_smul_left]
      rw [heq]
      exact (((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ v w)).const_add (inner ℝ u w)).congr_deriv
        (one_mul _)
    have hmul := hhead.mul ih
    have heq_fun : ((fun s : ℝ => inner ℝ (u + s • v) w) * fun s => evalWick (α, ws) (u + s • v)) =
        fun s => evalWick (α, w :: ws) (u + s • v) := by
      funext s; simp only [Pi.mul_apply, evalWick, List.map_cons, List.prod_cons]; ring
    rw [heq_fun] at hmul
    refine hmul.congr_deriv ?_
    simp only [derivPair, List.map_cons, List.map_map, List.sum_cons, zero_smul, add_zero]
    have h1 : inner ℝ v w * evalWick (α, ws) u = evalWick (α * inner ℝ v w, ws) u := by
      simp only [evalWick]; ring
    have h2 : inner ℝ u w * ((derivPair v α ws).map (fun p => evalWick p u)).sum =
        ((derivPair v α ws).map ((fun p => evalWick p u) ∘ fun p => (p.1, w :: p.2))).sum := by
      have hmul_sum : ∀ (a : ℝ) (l : List ℝ), a * l.sum = (l.map (a * ·)).sum := by
        intro a l
        induction l with
        | nil => simp
        | cons x xs ih => simp [mul_add, ih]
      rw [hmul_sum, List.map_map]
      congr 1; ext p; simp only [Function.comp_def, evalWick, List.map_cons, List.prod_cons]; ring
    rw [h1, h2]

private def stepPair (v : R3) (t : ℝ × List R3) : List (ℝ × List R3) :=
  (-t.1, v :: t.2) :: derivPair v t.1 t.2

private lemma iteratedFDeriv_unitGauss_wick :
    ∀ (j : ℕ) (m : Fin j → R3),
      ∃ ts : List (ℝ × List R3),
        ts.length ≤ j.factorial ∧
        (∀ t ∈ ts, t.2.length ≤ j ∧ |t.1| * (t.2.map norm).prod ≤ ∏ i : Fin j, ‖m i‖) ∧
        (∀ u : R3, iteratedFDeriv ℝ j unitGauss u m =
          (ts.map (fun t => evalWick t u)).sum * unitGauss u) := by
  intro j
  induction j with
  | zero =>
    intro m
    refine ⟨[(1, [])], by simp, ?_, fun u => ?_⟩
    · intro t ht; simp only [List.mem_singleton] at ht; subst ht; simp
    · simp [iteratedFDeriv_zero_apply, evalWick]
  | succ j ih =>
    intro m
    let v : R3 := m 0
    let m' : Fin j → R3 := Fin.tail m
    obtain ⟨ts, hlen, hbd, heval⟩ := ih m'
    let ts' : List (ℝ × List R3) := ts.flatMap (stepPair v)
    refine ⟨ts', ?_, ?_, fun u => ?_⟩
    · have hstep_len : ∀ t ∈ ts, (stepPair v t).length ≤ j + 1 := by
        intro t ht
        simp only [stepPair, List.length_cons, derivPair_length]
        exact Nat.succ_le_succ (hbd t ht).1
      calc ts'.length = (ts.map (fun t => (stepPair v t).length)).sum := List.length_flatMap
        _ ≤ (ts.map (fun _ => j + 1)).sum := by
            clear heval hlen
            induction ts with
            | nil => simp
            | cons a l ihl =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (hstep_len a (List.mem_cons_self ..))
                (ihl (fun t ht => hbd t (List.mem_cons_of_mem _ ht))
                  (fun t ht => hstep_len t (List.mem_cons_of_mem _ ht)))
        _ = ts.length * (j + 1) := by simp
        _ ≤ j.factorial * (j + 1) := Nat.mul_le_mul_right _ hlen
        _ = (j + 1).factorial := by rw [Nat.factorial_succ, mul_comm]
    · intro p hp
      rw [List.mem_flatMap] at hp
      obtain ⟨t, ht, hp'⟩ := hp
      obtain ⟨htlen, htbd⟩ := hbd t ht
      have hprod_eq : ∏ i : Fin (j + 1), ‖m i‖ = ‖v‖ * ∏ i : Fin j, ‖m' i‖ := by
        rw [Fin.prod_univ_succ]; rfl
      rw [hprod_eq]
      simp only [stepPair, List.mem_cons] at hp'
      rcases hp' with rfl | hp''
      · refine ⟨Nat.succ_le_succ htlen, ?_⟩
        simp only [List.map_cons, List.prod_cons, abs_neg]
        calc |t.1| * (‖v‖ * (t.2.map norm).prod)
            = ‖v‖ * (|t.1| * (t.2.map norm).prod) := by ring
          _ ≤ ‖v‖ * ∏ i : Fin j, ‖m' i‖ := mul_le_mul_of_nonneg_left htbd (norm_nonneg _)
      · obtain ⟨hplen, hpbd⟩ := derivPair_bounds v t.1 t.2 p hp''
        refine ⟨by omega, ?_⟩
        calc |p.1| * (p.2.map norm).prod
            ≤ |t.1| * ‖v‖ * (t.2.map norm).prod := hpbd
          _ = ‖v‖ * (|t.1| * (t.2.map norm).prod) := by ring
          _ ≤ ‖v‖ * ∏ i : Fin j, ‖m' i‖ := mul_le_mul_of_nonneg_left htbd (norm_nonneg _)
    · -- Compute directional derivative along v = m 0 at u.
      have hcomp : iteratedFDeriv ℝ (j + 1) unitGauss u m =
          deriv (fun s : ℝ => iteratedFDeriv ℝ j unitGauss (u + s • v) m') 0 := by
        rw [iteratedFDeriv_succ_apply_left]
        let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => R3) ℝ m'
        have hcd : DifferentiableAt ℝ (iteratedFDeriv ℝ j unitGauss) u :=
          (unitGauss_contDiff.iteratedFDeriv_right (m := (1 : ℕ)) (by simp)).differentiable (by norm_num) u
        have hfd : HasFDerivAt (fun z => iteratedFDeriv ℝ j unitGauss z m')
            (ev.comp (fderiv ℝ (iteratedFDeriv ℝ j unitGauss) u)) u :=
          ev.hasFDerivAt.comp u hcd.hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ => u + s • v) v 0 :=
          (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u).congr_deriv (one_smul ℝ v)
        have hfd' : HasFDerivAt (fun z => iteratedFDeriv ℝ j unitGauss z m')
            (ev.comp (fderiv ℝ (iteratedFDeriv ℝ j unitGauss) u)) (u + (0 : ℝ) • v) := by
          simpa only [zero_smul, add_zero] using hfd
        have hdir := hfd'.comp_hasDerivAt (0 : ℝ) hline
        exact hdir.deriv.symm
      rw [hcomp]
      simp_rw [heval]
      have hterm_deriv (t : ℝ × List R3) :
          HasDerivAt (fun s : ℝ => evalWick t (u + s • v) * unitGauss (u + s • v))
            (((stepPair v t).map (fun p => evalWick p u)).sum * unitGauss u) 0 := by
        have h1 := (derivPair_hasDerivAt u v t.1 t.2).mul (unitGauss_line_deriv u v)
        refine h1.congr_deriv ?_
        simp only [stepPair, List.map_cons, List.sum_cons, zero_smul, add_zero]
        have hneg : evalWick (-t.1, v :: t.2) u = -inner ℝ u v * evalWick t u := by
          simp only [evalWick, List.map_cons, List.prod_cons]; ring
        rw [hneg]; ring
      have hsum_deriv : ∀ l : List (ℝ × List R3),
          HasDerivAt (fun s : ℝ => (l.map (fun t => evalWick t (u + s • v))).sum * unitGauss (u + s • v))
            (((l.flatMap (stepPair v)).map (fun p => evalWick p u)).sum * unitGauss u) 0 := by
        intro l
        induction l with
        | nil =>
          simpa only [List.map_nil, List.sum_nil, zero_mul, List.flatMap_nil] using
            hasDerivAt_const (0 : ℝ) (0 : ℝ)
        | cons t l ihl =>
          have heq : (fun s : ℝ => ((t :: l).map (fun q => evalWick q (u + s • v))).sum * unitGauss (u + s • v)) =
              fun s => evalWick t (u + s • v) * unitGauss (u + s • v) +
                (l.map (fun q => evalWick q (u + s • v))).sum * unitGauss (u + s • v) := by
            funext s; simp only [List.map_cons, List.sum_cons, add_mul]
          rw [heq]
          exact ((hterm_deriv t).add ihl).congr_deriv
            (by simp only [List.flatMap_cons, List.map_append, List.sum_append, add_mul])
      exact (hsum_deriv ts).deriv

theorem iteratedFDeriv_unitGauss_le (j : ℕ) (u : R3) :
    ‖iteratedFDeriv ℝ j unitGauss u‖ ≤
      (j.factorial : ℝ) * (1 + ‖u‖) ^ j * Real.exp (-‖u‖ ^ 2 / 2) := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  obtain ⟨ts, hlen, hbd, heval⟩ := iteratedFDeriv_unitGauss_wick j m
  have hpos : 0 < unitGauss u := Real.exp_pos _
  rw [heval u, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
  have hterm_le (t : ℝ × List R3) (ht : t ∈ ts) :
      |evalWick t u| ≤ (1 + ‖u‖) ^ j * ∏ i : Fin j, ‖m i‖ := by
    obtain ⟨htlen, htbd⟩ := hbd t ht
    have hprod_le : ∀ ws : List R3,
        |(ws.map (fun w => inner ℝ u w)).prod| ≤ (1 + ‖u‖) ^ ws.length * (ws.map norm).prod := by
      intro ws
      induction ws with
      | nil => simp
      | cons w ws ihw =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, abs_mul, pow_succ]
        have hw : |inner ℝ u w| ≤ (1 + ‖u‖) * ‖w‖ :=
          (abs_real_inner_le_norm u w).trans
            (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg u]) (norm_nonneg w))
        calc |inner ℝ u w| * |(ws.map (fun w => inner ℝ u w)).prod|
            ≤ ((1 + ‖u‖) * ‖w‖) * ((1 + ‖u‖) ^ ws.length * (ws.map norm).prod) :=
              mul_le_mul hw ihw (abs_nonneg _) (by positivity)
          _ = (1 + ‖u‖) ^ ws.length * (1 + ‖u‖) * (‖w‖ * (ws.map norm).prod) := by ring
    have h1 : |evalWick t u| ≤ (1 + ‖u‖) ^ t.2.length * (|t.1| * (t.2.map norm).prod) := by
      rw [evalWick, abs_mul]
      calc |t.1| * |(t.2.map (fun w => inner ℝ u w)).prod|
          ≤ |t.1| * ((1 + ‖u‖) ^ t.2.length * (t.2.map norm).prod) :=
            mul_le_mul_of_nonneg_left (hprod_le t.2) (abs_nonneg _)
        _ = (1 + ‖u‖) ^ t.2.length * (|t.1| * (t.2.map norm).prod) := by ring
    have hpow : (1 + ‖u‖) ^ t.2.length ≤ (1 + ‖u‖) ^ j :=
      pow_le_pow_right₀ (by linarith [norm_nonneg u]) htlen
    exact h1.trans (mul_le_mul hpow htbd
      (mul_nonneg (abs_nonneg _) (List.prod_nonneg (by simp [norm_nonneg]))) (by positivity))
  have hsum_le : |(ts.map (fun t => evalWick t u)).sum| ≤
      (ts.length : ℝ) * ((1 + ‖u‖) ^ j * ∏ i : Fin j, ‖m i‖) := by
    have haux : ∀ l : List (ℝ × List R3), (∀ t ∈ l, |evalWick t u| ≤ (1 + ‖u‖) ^ j * ∏ i : Fin j, ‖m i‖) →
        |(l.map (fun t => evalWick t u)).sum| ≤ (l.length : ℝ) * ((1 + ‖u‖) ^ j * ∏ i : Fin j, ‖m i‖) := by
      intro l hl
      induction l with
      | nil => simp
      | cons t l ihl =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hl t (List.mem_cons_self ..)
        have h2 := ihl (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        linarith [abs_add_le (evalWick t u) (l.map (fun t => evalWick t u)).sum]
    exact haux ts hterm_le
  have hlenR : (ts.length : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast hlen
  have hbase_nn : 0 ≤ (1 + ‖u‖) ^ j * ∏ i : Fin j, ‖m i‖ :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have h1 := hsum_le.trans (mul_le_mul_of_nonneg_right hlenR hbase_nn)
  calc |(ts.map (fun t => evalWick t u)).sum| * unitGauss u
      ≤ (j.factorial : ℝ) * ((1 + ‖u‖) ^ j * ∏ i : Fin j, ‖m i‖) * unitGauss u :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (j.factorial : ℝ) * (1 + ‖u‖) ^ j * Real.exp (-‖u‖ ^ 2 / 2) * ∏ i : Fin j, ‖m i‖ := by
        dsimp [unitGauss]; ring

theorem prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

theorem iteratedFDeriv_jitterGaussian_le {ε : ℝ} (hε : 0 < ε) (j : ℕ) (z : R3) :
    ‖iteratedFDeriv ℝ j (jitterGaussian ε) z‖ ≤
      (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) * (ε ^ j)⁻¹ * (j.factorial : ℝ) *
        jitterMomentBound j * Real.exp (-‖z‖ ^ 2 / (4 * ε ^ 2)) := by
  let a : ℝ := (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ))
  let L : R3 →L[ℝ] R3 := ε⁻¹ • ContinuousLinearMap.id ℝ R3
  have hg_eq : jitterGaussian ε = fun x => a * unitGauss (L x) := by
    funext x
    rw [jitterGaussian, ite_eq_left hε]
    have hLx : L x = ε⁻¹ • x := rfl
    dsimp [a, unitGauss]
    rw [hLx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_pow, inv_pow,
      show -((ε ^ 2)⁻¹ * ‖x‖ ^ 2) / 2 = -‖x‖ ^ 2 / (2 * ε ^ 2) by field_simp [hε.ne']]
  have hL_norm : ‖L‖ ≤ ε⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hε.le) fun v => ?_
    simp [L, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  have hcomp_eq : iteratedFDeriv ℝ j (fun x => a * unitGauss (L x)) z =
      a • ((iteratedFDeriv ℝ j unitGauss (L z)).compContinuousLinearMap (fun _ => L)) := by
    have hsm : iteratedFDeriv ℝ j (fun x => a • (unitGauss ∘ L) x) z =
        a • iteratedFDeriv ℝ j (unitGauss ∘ L) z :=
      iteratedFDeriv_const_smul_apply (f := unitGauss ∘ L) (i := j) (x := z) (a := a)
        (((unitGauss_contDiff.comp L.contDiff).of_le (by simp : (j : WithTop ℕ∞) ≤ ⊤)).contDiffAt)
    have hcomp := L.iteratedFDeriv_comp_right unitGauss_contDiff z (i := j) (by simp)
    have hfun : (fun x => a * unitGauss (L x)) = fun x => a • (unitGauss ∘ L) x := rfl
    rw [hfun, hsm, hcomp]
  rw [hg_eq, hcomp_eq, norm_smul, Real.norm_of_nonneg (by dsimp [a]; positivity)]
  have hnorm_comp : ‖(iteratedFDeriv ℝ j unitGauss (L z)).compContinuousLinearMap (fun _ => L)‖ ≤
      ‖iteratedFDeriv ℝ j unitGauss (L z)‖ * (ε ^ j)⁻¹ := by
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j unitGauss (L z)) (fun _ : Fin j => L)
    refine h1.trans ?_
    rw [← inv_pow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ _i : Fin j, ‖L‖ ≤ ∏ _i : Fin j, ε⁻¹ :=
          prod_le_prod_of_nonneg Finset.univ (fun _ _ => norm_nonneg _) (fun _ _ => hL_norm)
      _ = (ε⁻¹) ^ j := by simp
  have hLz_norm : ‖L z‖ = ‖z‖ / ε := by
    simp [L, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), div_eq_inv_mul]
  have hu_bd := iteratedFDeriv_unitGauss_le j (L z)
  rw [hLz_norm] at hu_bd
  have hexp_split : Real.exp (-(‖z‖ / ε) ^ 2 / 2) =
      Real.exp (-(‖z‖ / ε) ^ 2 / 4) * Real.exp (-‖z‖ ^ 2 / (4 * ε ^ 2)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hε.ne']; ring
  rw [hexp_split] at hu_bd
  have hmom := rpow_exp_le_jitterMomentBound j (div_nonneg (norm_nonneg z) hε.le)
  have hu_bd2 : ‖iteratedFDeriv ℝ j unitGauss (L z)‖ ≤
      (j.factorial : ℝ) * jitterMomentBound j * Real.exp (-‖z‖ ^ 2 / (4 * ε ^ 2)) := by
    calc ‖iteratedFDeriv ℝ j unitGauss (L z)‖
        ≤ (j.factorial : ℝ) * ((1 + ‖z‖ / ε) ^ j * Real.exp (-(‖z‖ / ε) ^ 2 / 4)) *
            Real.exp (-‖z‖ ^ 2 / (4 * ε ^ 2)) := by linarith
      _ ≤ (j.factorial : ℝ) * jitterMomentBound j * Real.exp (-‖z‖ ^ 2 / (4 * ε ^ 2)) := by
          gcongr
  calc a * ‖(iteratedFDeriv ℝ j unitGauss (L z)).compContinuousLinearMap (fun _ => L)‖
      ≤ a * (‖iteratedFDeriv ℝ j unitGauss (L z)‖ * (ε ^ j)⁻¹) :=
        mul_le_mul_of_nonneg_left hnorm_comp (by dsimp [a]; positivity)
    _ ≤ a * (((j.factorial : ℝ) * jitterMomentBound j * Real.exp (-‖z‖ ^ 2 / (4 * ε ^ 2))) * (ε ^ j)⁻¹) := by
        gcongr
    _ = a * (ε ^ j)⁻¹ * (j.factorial : ℝ) * jitterMomentBound j * Real.exp (-‖z‖ ^ 2 / (4 * ε ^ 2)) := by
        ring

/-! ### 4. Real-Analyticity (`ContDiff ℝ ⊤`) of Laplace Integrals and Convolution Derivatives -/

theorem contDiff_top_laplace_integral {E Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] {μ : Measure Z}
    {w : Z → ℝ} {L : Z → (E →L[ℝ] ℝ)} {M : ℝ}
    (hM : 0 ≤ M)
    (hw : Integrable w μ)
    (hL_meas : ∀ v : E, AEStronglyMeasurable (fun z => L z v) μ)
    (hL_bd : ∀ᵐ z ∂μ, ‖L z‖ ≤ M) :
    ContDiff ℝ ⊤ (fun y : E => ∫ z, w z * Real.exp (L z y) ∂μ) := by
  rw [contDiff_iff_contDiffAt]
  intro y₀
  have hprod_aem : ∀ {k : ℕ} (m : Fin k → E) (s : Finset (Fin k)),
      AEStronglyMeasurable (fun z => ∏ j ∈ s, L z (m j)) μ := by
    intro k m s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty] using (aestronglyMeasurable_const (b := (1 : ℝ)))
    | insert a s ha ih =>
      have heq : (fun z => ∏ j ∈ insert a s, L z (m j)) = fun z => L z (m a) * ∏ j ∈ s, L z (m j) := by
        funext z; exact Finset.prod_insert ha
      rw [heq]
      exact (hL_meas (m a)).mul ih
  have hmono_int (k : ℕ) (m : Fin k → E) :
      Integrable (fun z => (w z * Real.exp (L z y₀)) * ∏ j : Fin k, L z (m j)) μ := by
    refine (hw.norm.const_mul (Real.exp (M * ‖y₀‖) * M ^ k * ∏ j : Fin k, ‖m j‖)).mono' ?_ ?_
    · exact (hw.aestronglyMeasurable.mul
        (Real.continuous_exp.comp_aestronglyMeasurable (hL_meas y₀))).mul
        (hprod_aem m Finset.univ)
    · filter_upwards [hL_bd] with z hz
      have hy0 : L z y₀ ≤ M * ‖y₀‖ :=
        (le_abs_self _).trans (((L z).le_opNorm y₀).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
      have hprod : ‖∏ j : Fin k, L z (m j)‖ ≤ M ^ k * ∏ j : Fin k, ‖m j‖ := by
        rw [norm_prod]
        calc ∏ j : Fin k, ‖L z (m j)‖
            ≤ ∏ j : Fin k, (M * ‖m j‖) :=
              prod_le_prod_of_nonneg Finset.univ (fun _ _ => norm_nonneg _) fun j _ =>
                ((L z).le_opNorm (m j)).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
          _ = M ^ k * ∏ j : Fin k, ‖m j‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖w z‖ * Real.exp (L z y₀) * ‖∏ j : Fin k, L z (m j)‖
          ≤ ‖w z‖ * Real.exp (M * ‖y₀‖) * (M ^ k * ∏ j : Fin k, ‖m j‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy0) (norm_nonneg _))
              hprod (norm_nonneg _) (by positivity)
        _ = (Real.exp (M * ‖y₀‖) * M ^ k * ∏ j : Fin k, ‖m j‖) * ‖w z‖ := by ring
  let W : ℝ := ∫ z, ‖w z‖ ∂μ
  have hW_nn : 0 ≤ W := integral_nonneg fun _ => norm_nonneg _
  let K : ℝ := Real.exp (M * ‖y₀‖) * W
  have hK_nn : 0 ≤ K := mul_nonneg (Real.exp_pos _).le hW_nn
  let fP (k : ℕ) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => E) ℝ :=
    { toFun := fun m => (k.factorial : ℝ)⁻¹ * ∫ z, (w z * Real.exp (L z y₀)) * ∏ j : Fin k, L z (m j) ∂μ
      map_update_add' := fun m i x y => by
        have hpt (z : Z) :
            (w z * Real.exp (L z y₀)) * ∏ j : Fin k, L z (Function.update m i (x + y) j) =
            (w z * Real.exp (L z y₀)) * ∏ j : Fin k, L z (Function.update m i x j) +
            (w z * Real.exp (L z y₀)) * ∏ j : Fin k, L z (Function.update m i y j) := by
          have h1 := Finset.mul_prod_erase Finset.univ
            (fun j => L z (Function.update m i (x + y) j)) (Finset.mem_univ i)
          have h2 := Finset.mul_prod_erase Finset.univ
            (fun j => L z (Function.update m i x j)) (Finset.mem_univ i)
          have h3 := Finset.mul_prod_erase Finset.univ
            (fun j => L z (Function.update m i y j)) (Finset.mem_univ i)
          have herr (v : E) : (∏ j ∈ Finset.univ.erase i, L z (Function.update m i v j)) =
              ∏ j ∈ Finset.univ.erase i, L z (m j) :=
            Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [← h1, ← h2, ← h3]
          rw [Function.update_self, Function.update_self, Function.update_self,
            herr, herr, herr, map_add]
          ring
        simp_rw [hpt]
        rw [integral_add (hmono_int k _) (hmono_int k _), mul_add]
      map_update_smul' := fun m i r x => by
        have hpt (z : Z) :
            (w z * Real.exp (L z y₀)) * ∏ j : Fin k, L z (Function.update m i (r • x) j) =
            r * ((w z * Real.exp (L z y₀)) * ∏ j : Fin k, L z (Function.update m i x j)) := by
          have h1 := Finset.mul_prod_erase Finset.univ
            (fun j => L z (Function.update m i (r • x) j)) (Finset.mem_univ i)
          have h2 := Finset.mul_prod_erase Finset.univ
            (fun j => L z (Function.update m i x j)) (Finset.mem_univ i)
          have herr (v : E) : (∏ j ∈ Finset.univ.erase i, L z (Function.update m i v j)) =
              ∏ j ∈ Finset.univ.erase i, L z (m j) :=
            Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [← h1, ← h2]
          rw [Function.update_self, Function.update_self, herr, herr, map_smul, smul_eq_mul]
          ring
        simp_rw [hpt]
        rw [integral_const_mul]
        simp only [RingHom.id_apply, smul_eq_mul]
        ring }
  have hP_bd (k : ℕ) (m : Fin k → E) :
      ‖fP k m‖ ≤ ((k.factorial : ℝ)⁻¹ * (K * M ^ k)) * ∏ j : Fin k, ‖m j‖ := by
    dsimp [fP]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hint_norm : |∫ z, (w z * Real.exp (L z y₀)) * ∏ j : Fin k, L z (m j) ∂μ| ≤
        (Real.exp (M * ‖y₀‖) * M ^ k * ∏ j : Fin k, ‖m j‖) * W := by
      dsimp [W]
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hw.norm.const_mul _) ?_
      filter_upwards [hL_bd] with z hz
      have hy0 : L z y₀ ≤ M * ‖y₀‖ :=
        (le_abs_self _).trans (((L z).le_opNorm y₀).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
      have hprod : ‖∏ j : Fin k, L z (m j)‖ ≤ M ^ k * ∏ j : Fin k, ‖m j‖ := by
        rw [norm_prod]
        calc ∏ j : Fin k, ‖L z (m j)‖
            ≤ ∏ j : Fin k, (M * ‖m j‖) :=
              prod_le_prod_of_nonneg Finset.univ (fun _ _ => norm_nonneg _) fun j _ =>
                ((L z).le_opNorm (m j)).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
          _ = M ^ k * ∏ j : Fin k, ‖m j‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖w z‖ * Real.exp (L z y₀) * ‖∏ j : Fin k, L z (m j)‖
          ≤ ‖w z‖ * Real.exp (M * ‖y₀‖) * (M ^ k * ∏ j : Fin k, ‖m j‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy0) (norm_nonneg _))
              hprod (norm_nonneg _) (by positivity)
        _ = (Real.exp (M * ‖y₀‖) * M ^ k * ∏ j : Fin k, ‖m j‖) * ‖w z‖ := by ring
    calc (k.factorial : ℝ)⁻¹ * |∫ z, (w z * Real.exp (L z y₀)) * ∏ j : Fin k, L z (m j) ∂μ|
        ≤ (k.factorial : ℝ)⁻¹ * ((Real.exp (M * ‖y₀‖) * M ^ k * ∏ j : Fin k, ‖m j‖) * W) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = (k.factorial : ℝ)⁻¹ * (K * M ^ k) * ∏ j : Fin k, ‖m j‖ := by dsimp [K]; ring
  let p : FormalMultilinearSeries ℝ E ℝ := fun k => (fP k).mkContinuous _ (hP_bd k)
  have hr_le : (1 : ℝ≥0∞) ≤ p.radius := by
    have h1 := p.le_radius_of_bound (K * Real.exp M) (r := (1 : ℝ≥0)) fun k => by
      have hpk : ‖p k‖ ≤ (k.factorial : ℝ)⁻¹ * (K * M ^ k) :=
        ContinuousMultilinearMap.opNorm_le_bound (by positivity) (hP_bd k)
      have hexp := Real.pow_div_factorial_le_exp M hM k
      simp only [NNReal.coe_one, one_pow, mul_one]
      calc ‖p k‖ ≤ (k.factorial : ℝ)⁻¹ * (K * M ^ k) := hpk
        _ = K * (M ^ k / (k.factorial : ℝ)) := by ring
        _ ≤ K * Real.exp M := mul_le_mul_of_nonneg_left hexp hK_nn
    exact h1
  have hsum (h : E) : HasSum (fun k => p k (fun _ => h)) (∫ z, w z * Real.exp (L z (y₀ + h)) ∂μ) := by
    let g (k : ℕ) (z : Z) : ℝ := (k.factorial : ℝ)⁻¹ * ((w z * Real.exp (L z y₀)) * (L z h) ^ k)
    have hpk_eq (k : ℕ) : p k (fun _ => h) = ∫ z, g k z ∂μ := by
      change (k.factorial : ℝ)⁻¹ * ∫ z, (w z * Real.exp (L z y₀)) * ∏ _ : Fin k, L z h ∂μ = _
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp [g]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hg_int (k : ℕ) : Integrable (g k) μ := by
      have h1 := (hmono_int k (fun _ => h)).const_mul (k.factorial : ℝ)⁻¹
      refine h1.congr (ae_of_all _ fun z => ?_)
      dsimp [g]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hg_sum : Summable (fun k => ∫ z, ‖g k z‖ ∂μ) := by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
        (fun k => ?_) ((Real.summable_pow_div_factorial (M * ‖h‖)).mul_left K)
      let Ck : ℝ := Real.exp (M * ‖y₀‖) * ((M * ‖h‖) ^ k / (k.factorial : ℝ))
      have hle : ∫ z, ‖g k z‖ ∂μ ≤ ∫ z, Ck * ‖w z‖ ∂μ := by
        refine integral_mono_ae (hg_int k).norm (hw.norm.const_mul Ck) ?_
        filter_upwards [hL_bd] with z hz
        have hy0 : L z y₀ ≤ M * ‖y₀‖ :=
          (le_abs_self _).trans (((L z).le_opNorm y₀).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
        have hLh : |L z h| ≤ M * ‖h‖ :=
          ((L z).le_opNorm h).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
        dsimp [g, Ck]
        rw [abs_mul, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹),
          abs_of_pos (Real.exp_pos _)]
        calc (k.factorial : ℝ)⁻¹ * (|w z| * Real.exp (L z y₀) * |L z h| ^ k)
            ≤ (k.factorial : ℝ)⁻¹ * (|w z| * Real.exp (M * ‖y₀‖) * (M * ‖h‖) ^ k) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy0) (abs_nonneg _))
                  (pow_le_pow_left₀ (abs_nonneg _) hLh k) (pow_nonneg (abs_nonneg _) k) (by positivity))
                (by positivity)
          _ = Real.exp (M * ‖y₀‖) * ((M * ‖h‖) ^ k / (k.factorial : ℝ)) * |w z| := by ring
      refine hle.trans_eq ?_
      rw [integral_const_mul]
      dsimp [Ck, K, W]; ring
    have htsum_pt (z : Z) : (∑' k : ℕ, g k z) = w z * Real.exp (L z (y₀ + h)) := by
      have heq : (fun k : ℕ => g k z) =
          fun k => (w z * Real.exp (L z y₀)) * ((L z h) ^ k / (k.factorial : ℝ)) := by
        funext k; dsimp [g]; ring
      have hexp : Real.exp (L z h) = ∑' k : ℕ, (L z h) ^ k / (k.factorial : ℝ) := by
        rw [Real.exp_eq_exp_ℝ]
        exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (L z h)
      rw [heq, tsum_mul_left, ← hexp, mul_assoc, ← Real.exp_add, ← map_add]
    have hhs := MeasureTheory.hasSum_integral_of_summable_integral_norm hg_int hg_sum
    simp_rw [← hpk_eq, htsum_pt] at hhs
    exact hhs
  have hball : HasFPowerSeriesOnBall (fun y : E => ∫ z, w z * Real.exp (L z y) ∂μ) p y₀ 1 :=
    { r_le := hr_le
      r_pos := zero_lt_one
      hasSum := fun {h} _ => hsum h }
  exact hball.analyticAt.contDiffAt

theorem iteratedFDeriv_conv {ρ : R3 → ℝ} {g : R3 → ℝ}
    (hρ : Integrable ρ volume) (hg : ContDiff ℝ ⊤ g)
    (hbd : ∀ j : ℕ, ∃ B : ℝ, ∀ z : R3, ‖iteratedFDeriv ℝ j g z‖ ≤ B) :
    ∀ (j : ℕ) (y : R3),
      iteratedFDeriv ℝ j (fun y : R3 => ∫ x, ρ x * g (y - x)) y =
        ∫ x, ρ x • iteratedFDeriv ℝ j g (y - x) := by
  have hstep : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : R3 → E), ContDiff ℝ ⊤ f →
      (∀ k : ℕ, ∃ B : ℝ, ∀ z : R3, ‖iteratedFDeriv ℝ k f z‖ ≤ B) →
      ∀ (y : R3), HasFDerivAt (fun u : R3 => ∫ x, ρ x • f (u - x))
        (∫ x, ρ x • fderiv ℝ f (y - x)) y := by
    intro E _ _ _ f hf hfb y
    obtain ⟨B0, hB0⟩ := hfb 0
    obtain ⟨B1, hB1⟩ := hfb 1
    have hB0' (z : R3) : ‖f z‖ ≤ B0 := by simpa only [norm_iteratedFDeriv_zero] using hB0 z
    have hB1' (z : R3) : ‖fderiv ℝ f z‖ ≤ B1 := by simpa only [norm_iteratedFDeriv_one] using hB1 z
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun u x => ρ x • fderiv ℝ f (u - x))
      (bound := fun x => B1 * ‖ρ x‖) univ_mem
    · exact .of_forall fun u =>
        hρ.aestronglyMeasurable.smul (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · refine (hρ.norm.const_mul B0).mono'
        (hρ.aestronglyMeasurable.smul (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [norm_smul, mul_comm B0]
      exact mul_le_mul_of_nonneg_left (hB0' _) (norm_nonneg _)
    · exact hρ.aestronglyMeasurable.smul
        ((hf.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · exact ae_of_all _ fun x u _ => by
        rw [norm_smul, mul_comm B1]
        exact mul_le_mul_of_nonneg_left (hB1' _) (norm_nonneg _)
    · exact hρ.norm.const_mul B1
    · exact .of_forall fun x u _ => by
        have hfd := (hf.differentiable (by simp) (u - x)).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const x)
        exact ((hfd.const_smul (ρ x)).congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_fderiv
          (by simp only [ContinuousLinearMap.comp_id])
  have hmain : ∀ (j : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : R3 → E), ContDiff ℝ ⊤ f →
      (∀ k : ℕ, ∃ B : ℝ, ∀ z : R3, ‖iteratedFDeriv ℝ k f z‖ ≤ B) →
      ∀ y : R3, iteratedFDeriv ℝ j (fun y : R3 => ∫ x, ρ x • f (y - x)) y =
        ∫ x, ρ x • iteratedFDeriv ℝ j f (y - x) := by
    intro j
    induction j with
    | zero =>
      intro E _ _ _ f hf hfb y
      ext m
      rw [iteratedFDeriv_zero_apply]
      obtain ⟨B0, hB0⟩ := hfb 0
      have hint : Integrable (fun x => ρ x • iteratedFDeriv ℝ 0 f (y - x)) volume := by
        refine (hρ.norm.const_mul B0).mono'
          (hρ.aestronglyMeasurable.smul
            ((hf.continuous_iteratedFDeriv (m := 0) (by simp)).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [norm_smul, mul_comm B0]
        exact mul_le_mul_of_nonneg_left (hB0 _) (norm_nonneg _)
      let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => R3) E m
      have hcomm := ev.integral_comp_comm hint
      simpa only [ev, ContinuousMultilinearMap.apply_apply, smul_apply,
        iteratedFDeriv_zero_apply] using hcomm
    | succ j ih =>
      intro E _ _ _ f hf hfb y
      have hf' : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right (m := ⊤) le_rfl
      have hfb' : ∀ k : ℕ, ∃ B : ℝ, ∀ z : R3, ‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖ ≤ B := fun k => by
        obtain ⟨B, hB⟩ := hfb (k + 1)
        exact ⟨B, fun z => by simpa only [norm_iteratedFDeriv_fderiv] using hB z⟩
      have heq' := ih (fderiv ℝ f) hf' hfb'
      have hfd_eq : fderiv ℝ (fun y => ∫ x, ρ x • f (y - x)) = fun y => ∫ x, ρ x • fderiv ℝ f (y - x) :=
        funext fun y => (hstep f hf hfb y).fderiv
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      have h1 : iteratedFDeriv ℝ j (fderiv ℝ (fun y => ∫ x, ρ x • f (y - x))) y =
          ∫ x, ρ x • iteratedFDeriv ℝ j (fderiv ℝ f) (y - x) := by
        rw [hfd_eq]; exact heq' y
      rw [h1]
      let e := (continuousMultilinearCurryRightEquiv' ℝ j R3 E).symm
      obtain ⟨B, hB⟩ := hfb (j + 1)
      have : SecondCountableTopologyEither R3 (ContinuousMultilinearMap ℝ (fun _ : Fin j => R3) (R3 →L[ℝ] E)) :=
        ⟨Or.inl inferInstance⟩
      have hint : Integrable (fun x => ρ x • iteratedFDeriv ℝ j (fderiv ℝ f) (y - x)) volume := by
        refine (hρ.norm.const_mul B).mono'
          (hρ.aestronglyMeasurable.smul
            ((hf'.continuous_iteratedFDeriv (m := j) (by simp)).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [norm_smul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (by simpa only [norm_iteratedFDeriv_fderiv] using hB _) (norm_nonneg _)
      have hcomm := e.toLinearIsometry.toContinuousLinearMap.integral_comp_comm hint
      change e (∫ x, ρ x • iteratedFDeriv ℝ j (fderiv ℝ f) (y - x)) = _
      rw [show e (∫ x, ρ x • iteratedFDeriv ℝ j (fderiv ℝ f) (y - x)) =
          e.toLinearIsometry.toContinuousLinearMap (∫ x, ρ x • iteratedFDeriv ℝ j (fderiv ℝ f) (y - x)) from rfl,
        ← hcomm]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change e (ρ x • iteratedFDeriv ℝ j (fderiv ℝ f) (y - x)) = _
      rw [map_smul]
      congr 1
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  intro j y
  simpa only [smul_eq_mul] using hmain j g hg hbd y

/-! ### 5. Gaussian Difference Convolution and Newton-Shell Pair Kernel -/

theorem jitterGaussian_self_conv {ε : ℝ} (hε : 0 < ε) (u : R3) :
    (∫ z : R3, jitterGaussian ε (z + u) * jitterGaussian ε z) =
      jitterGaussian (Real.sqrt 2 * ε) u := by
  have hsq2 : 0 < Real.sqrt 2 * ε := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hε
  rw [jitterGaussian, ite_eq_left hsq2]
  simp_rw [jitterGaussian, ite_eq_left hε]
  have hpt (z : R3) :
      ((2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖z + u‖ ^ 2 / (2 * ε ^ 2))) *
        ((2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2))) =
      ((2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-‖u‖ ^ 2 / (4 * ε ^ 2))) *
        Real.exp (-((ε ^ 2)⁻¹ * ‖z + (1 / 2 : ℝ) • u‖ ^ 2)) := by
    have hnorm_id : ‖z + u‖ ^ 2 + ‖z‖ ^ 2 = 2 * ‖z + (1 / 2 : ℝ) • u‖ ^ 2 + (1 / 2) * ‖u‖ ^ 2 := by
      simp_rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hexp : Real.exp (-‖z + u‖ ^ 2 / (2 * ε ^ 2)) * Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2)) =
        Real.exp (-‖u‖ ^ 2 / (4 * ε ^ 2)) * Real.exp (-((ε ^ 2)⁻¹ * ‖z + (1 / 2 : ℝ) • u‖ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have h1 : -‖z + u‖ ^ 2 / (2 * ε ^ 2) + -‖z‖ ^ 2 / (2 * ε ^ 2) =
          -(‖z + u‖ ^ 2 + ‖z‖ ^ 2) / (2 * ε ^ 2) := by ring
      rw [h1, hnorm_id]
      field_simp [hε.ne']; ring
    calc _ = ((2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ))) *
          (Real.exp (-‖z + u‖ ^ 2 / (2 * ε ^ 2)) * Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2))) := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_add_right_eq_self (fun w : R3 => Real.exp (-((ε ^ 2)⁻¹ * ‖w‖ ^ 2))) ((1 / 2 : ℝ) • u),
    gaussian_R3_integral (by positivity : (0 : ℝ) < (ε ^ 2)⁻¹), div_inv_eq_mul]
  have hsq2_sq : (Real.sqrt 2 * ε) ^ 2 = 2 * ε ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  rw [hsq2_sq]
  have hcoeff : (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) *
      (Real.pi * ε ^ 2) ^ (3 / 2 : ℝ) = (2 * Real.pi * (2 * ε ^ 2)) ^ (-(3 / 2 : ℝ)) := by
    have h1 : (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) =
        (2 : ℝ) ^ (-3 : ℝ) * (Real.pi * ε ^ 2) ^ (-3 : ℝ) := by
      rw [← Real.rpow_add (by positivity), show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = -3 by norm_num,
        show 2 * Real.pi * ε ^ 2 = 2 * (Real.pi * ε ^ 2) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    have h2 : (2 * Real.pi * (2 * ε ^ 2)) ^ (-(3 / 2 : ℝ)) =
        (4 : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [show 2 * Real.pi * (2 * ε ^ 2) = 4 * (Real.pi * ε ^ 2) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    have h4 : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (-3 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h1, h2, h4, mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < Real.pi * ε ^ 2)]
    norm_num
  have hexp_eq : -‖u‖ ^ 2 / (4 * ε ^ 2) = -‖u‖ ^ 2 / (2 * (2 * ε ^ 2)) := by ring
  rw [hexp_eq]
  calc _ = ((2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) * (2 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) *
          (Real.pi * ε ^ 2) ^ (3 / 2 : ℝ)) * Real.exp (-‖u‖ ^ 2 / (2 * (2 * ε ^ 2))) := by ring
    _ = _ := by rw [hcoeff]

/-- Expected Coulomb potential of a separation vector `a` under two independent `N(0, ε² I₃)` jitters. -/
def jitterPairKernel (ε : ℝ) (a : R3) : ℝ :=
  ∫ u : R3, ‖a + u‖⁻¹ * jitterGaussian (Real.sqrt 2 * ε) u

private def jitterRadialWeight (s : ℝ) : ℝ :=
  4 * Real.pi * s ^ 2 * jitterGaussian (Real.sqrt 2) (WithLp.toLp 2 ![s, 0, 0])

private theorem jitterRadialWeight_eq (s : ℝ) :
    jitterRadialWeight s =
      4 * Real.pi * s ^ 2 * (4 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-s ^ 2 / 4) := by
  unfold jitterRadialWeight jitterGaussian
  rw [ite_eq_left (Real.sqrt_pos.mpr zero_lt_two)]
  have hnorm : ‖(WithLp.toLp 2 ![s, 0, 0] : R3)‖ ^ 2 = s ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp
  rw [hnorm, Real.sq_sqrt zero_le_two]
  have h1 : 2 * Real.pi * 2 = 4 * Real.pi := by ring
  have h2 : -s ^ 2 / (2 * 2) = -s ^ 2 / 4 := by ring
  rw [h1, h2]; ring

private theorem jitterRadialWeight_nonneg (s : ℝ) : 0 ≤ jitterRadialWeight s := by
  rw [jitterRadialWeight_eq]; positivity

private theorem jitterRadialWeight_integrates :
    IntegrableOn jitterRadialWeight (Ioi 0) volume ∧
    (∫ s in Ioi (0 : ℝ), jitterRadialWeight s) = 1 := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hint := jitterGaussian_integrable (Real.sqrt 2)
  have hpol := N.integral_polar_center_R3 hint (0 : R3)
  rw [jitterGaussian_integral hsq2] at hpol
  have hcongr : EqOn (fun s => 4 * Real.pi * (s ^ 2 * ∫ ω : Metric.sphere (0 : R3) 1,
      jitterGaussian (Real.sqrt 2) ((0 : R3) + s • (ω : R3)) ∂unitSphereMeasure))
      jitterRadialWeight (Ioi 0) := by
    intro s hs
    have hconst (ω : Metric.sphere (0 : R3) 1) :
        jitterGaussian (Real.sqrt 2) ((0 : R3) + s • (ω : R3)) =
          (4 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-s ^ 2 / 4) := by
      rw [jitterGaussian, ite_eq_left hsq2, zero_add, norm_smul, Real.norm_of_nonneg hs.out.le,
        norm_eq_of_mem_sphere ω, mul_one, Real.sq_sqrt zero_le_two,
        show 2 * Real.pi * 2 = 4 * Real.pi by ring,
        show -s ^ 2 / (2 * 2) = -s ^ 2 / 4 by ring]
    simp_rw [hconst]
    rw [integral_const, probReal_univ, one_smul, jitterRadialWeight_eq]
    ring
  have hint_w : IntegrableOn jitterRadialWeight (Ioi 0) volume := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (-1 : ℝ) < 2)
    refine (h1.const_mul (4 * Real.pi * (4 * Real.pi) ^ (-(3 / 2 : ℝ)))).congr (ae_of_all _ fun s => ?_)
    dsimp only
    rw [jitterRadialWeight_eq, Real.rpow_two, show -(1 / 4 : ℝ) * s ^ 2 = -s ^ 2 / 4 by ring]
    ring
  refine ⟨hint_w, ?_⟩
  rw [← integral_const_mul] at hpol
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, ← hpol]

theorem jitterPairKernel_eq_radial {ε : ℝ} (hε : 0 < ε) (a : R3) :
    jitterPairKernel ε a = ∫ s in Ioi (0 : ℝ), jitterRadialWeight s * (max ‖a‖ (ε * s))⁻¹ := by
  have hsq2 : 0 < Real.sqrt 2 * ε := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hε
  have hint : Integrable (fun u : R3 => ‖a + u‖⁻¹ * jitterGaussian (Real.sqrt 2 * ε) u) volume := by
    have hbg : AdmissibleBg (jitterGaussian (Real.sqrt 2 * ε)) :=
      ⟨jitterGaussian_nonneg _, jitterGaussian_integrable _,
        (2 * Real.pi * (Real.sqrt 2 * ε) ^ 2) ^ (-(3 / 2 : ℝ)), fun z => by
          rw [jitterGaussian, ite_eq_left hsq2]
          exact mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖z‖]) (by positivity)))⟩
    refine (integrable_inv_norm_mul_of_admissibleBg hbg (-a)).congr (ae_of_all _ fun u => ?_)
    dsimp only
    have hneg : -a - u = -(a + u) := by
      ext k; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply]; ring
    rw [hneg, norm_neg, mul_comm]
  unfold jitterPairKernel
  rw [N.integral_polar_center_R3 hint (0 : R3), ← integral_const_mul]
  have hpol_eq : EqOn (fun r => 4 * Real.pi * (r ^ 2 * ∫ ω : Metric.sphere (0 : R3) 1,
      ‖a + ((0 : R3) + r • (ω : R3))‖⁻¹ * jitterGaussian (Real.sqrt 2 * ε) ((0 : R3) + r • (ω : R3))
        ∂unitSphereMeasure))
      (fun r => ε⁻¹ * (jitterRadialWeight (ε⁻¹ * r) * (max ‖a‖ r)⁻¹)) (Ioi 0) := by
    intro r hr
    have hconst (ω : Metric.sphere (0 : R3) 1) :
        jitterGaussian (Real.sqrt 2 * ε) ((0 : R3) + r • (ω : R3)) =
          (4 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp (-r ^ 2 / (4 * ε ^ 2)) := by
      rw [jitterGaussian, ite_eq_left hsq2, zero_add, norm_smul, Real.norm_of_nonneg hr.out.le,
        norm_eq_of_mem_sphere ω, mul_one, mul_pow, Real.sq_sqrt zero_le_two,
        show 2 * Real.pi * (2 * ε ^ 2) = 4 * Real.pi * ε ^ 2 by ring,
        show -r ^ 2 / (2 * (2 * ε ^ 2)) = -r ^ 2 / (4 * ε ^ 2) by ring]
    have hnorm_rew (ω : Metric.sphere (0 : R3) 1) :
        ‖a + ((0 : R3) + r • (ω : R3))‖⁻¹ = ‖(-a) - r • (ω : R3)‖⁻¹ := by
      rw [zero_add]
      have hneg : (-a) - r • (ω : R3) = -(a + r • (ω : R3)) := by
        ext k; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply]; ring
      rw [hneg, norm_neg]
    simp_rw [hconst, hnorm_rew]
    rw [integral_mul_const, newton_shell_potential (-a) hr, norm_neg, jitterRadialWeight_eq]
    have he3 : (4 * Real.pi * ε ^ 2) ^ (-(3 / 2 : ℝ)) =
        (4 * Real.pi) ^ (-(3 / 2 : ℝ)) * (ε ^ 3)⁻¹ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
        show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -3 by norm_num, Real.rpow_neg hε.le]
      norm_cast
    rw [he3]
    have hexp : -(ε⁻¹ * r) ^ 2 / 4 = -r ^ 2 / (4 * ε ^ 2) := by field_simp [hε.ne']
    rw [hexp]
    field_simp [hε.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hpol_eq]
  -- Rescale r = ε * s on Ioi 0.
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi
    (fun r => jitterRadialWeight (ε⁻¹ * r) * (max ‖a‖ r)⁻¹) (0 : ℝ) hε
  simp only [mul_zero, smul_eq_mul] at hscale
  have h1 : (∫ s in Ioi (0 : ℝ), jitterRadialWeight (ε⁻¹ * (ε * s)) * (max ‖a‖ (ε * s))⁻¹) =
      ∫ s in Ioi (0 : ℝ), jitterRadialWeight s * (max ‖a‖ (ε * s))⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [inv_mul_cancel_left₀ hε.ne']
  rw [← h1, integral_const_mul, ← hscale]

theorem jitterPairKernel_le {ε : ℝ} (hε : 0 < ε) {a : R3} (ha : a ≠ 0) :
    jitterPairKernel ε a ≤ ‖a‖⁻¹ := by
  rw [jitterPairKernel_eq_radial hε a]
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨hw_int, hw_val⟩ := jitterRadialWeight_integrates
  have hdom : IntegrableOn (fun s => jitterRadialWeight s * ‖a‖⁻¹) (Ioi 0) volume :=
    hw_int.mul_const _
  have hInt : IntegrableOn (fun s => jitterRadialWeight s * (max ‖a‖ (ε * s))⁻¹) (Ioi 0) volume := by
    refine hdom.mono' (by
      have hm : Measurable jitterRadialWeight := by
        have heq : jitterRadialWeight = fun s =>
            4 * Real.pi * s ^ 2 * (4 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-s ^ 2 / 4) :=
          funext jitterRadialWeight_eq
        rw [heq]; fun_prop
      exact (hm.mul (measurable_const.max (measurable_const.mul measurable_id)).inv).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_of_nonneg (mul_nonneg (jitterRadialWeight_nonneg s)
        (inv_nonneg.mpr (le_trans ha_pos.le (le_max_left _ _))))]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha_pos (le_max_left _ _)) (jitterRadialWeight_nonneg s)
  calc (∫ s in Ioi (0 : ℝ), jitterRadialWeight s * (max ‖a‖ (ε * s))⁻¹)
      ≤ ∫ s in Ioi (0 : ℝ), jitterRadialWeight s * ‖a‖⁻¹ :=
        setIntegral_mono_on hInt hdom measurableSet_Ioi fun s _ =>
          mul_le_mul_of_nonneg_left (inv_anti₀ ha_pos (le_max_left _ _)) (jitterRadialWeight_nonneg s)
    _ = ‖a‖⁻¹ := by rw [integral_mul_const, hw_val, one_mul]

theorem jitterPairKernel_nonneg {ε : ℝ} (_hε : 0 < ε) (a : R3) :
    0 ≤ jitterPairKernel ε a :=
  integral_nonneg fun u => mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (jitterGaussian_nonneg _ u)

theorem jitterPairKernel_tendsto {a : R3} (ha : a ≠ 0) :
    Tendsto (fun ε => jitterPairKernel ε a) (𝓝[>] 0) (𝓝 ‖a‖⁻¹) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨hw_int, hw_val⟩ := jitterRadialWeight_integrates
  have hrew : (fun ε => jitterPairKernel ε a) =ᶠ[𝓝[>] 0]
      fun ε => ∫ s in Ioi (0 : ℝ), jitterRadialWeight s * (max ‖a‖ (ε * s))⁻¹ :=
    Filter.Eventually.mono self_mem_nhdsWithin fun ε hε => jitterPairKernel_eq_radial hε a
  refine Tendsto.congr' hrew.symm ?_
  have htarget : (∫ s in Ioi (0 : ℝ), jitterRadialWeight s * ‖a‖⁻¹) = ‖a‖⁻¹ := by
    rw [integral_mul_const, hw_val, one_mul]
  rw [← htarget]
  have hm_w : Measurable jitterRadialWeight := by
    have heq : jitterRadialWeight = fun s =>
        4 * Real.pi * s ^ 2 * (4 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-s ^ 2 / 4) :=
      funext jitterRadialWeight_eq
    rw [heq]; fun_prop
  refine tendsto_integral_filter_of_dominated_convergence (fun s => jitterRadialWeight s * ‖a‖⁻¹)
    (Eventually.of_forall fun ε =>
      (hm_w.mul (measurable_const.max (measurable_const.mul measurable_id)).inv).aestronglyMeasurable)
    (Filter.Eventually.mono self_mem_nhdsWithin fun ε _ => ae_of_all _ fun s => by
      rw [Real.norm_of_nonneg (mul_nonneg (jitterRadialWeight_nonneg s)
        (inv_nonneg.mpr (le_trans ha_pos.le (le_max_left _ _))))]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ ha_pos (le_max_left _ _)) (jitterRadialWeight_nonneg s))
    (hw_int.mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  have h1 : Tendsto (fun ε : ℝ => max ‖a‖ (ε * s)) (𝓝[>] 0) (𝓝 (max ‖a‖ (0 * s))) :=
    tendsto_const_nhds.max ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const s)
  rw [zero_mul, max_eq_left ha_pos.le] at h1
  exact (h1.inv₀ ha_pos.ne').const_mul (jitterRadialWeight s)

end

end LiebOxford.Blueprint.T2.A
