import LO1486_Defs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gauss' Formula on Three-Dimensional Balls

Establishes continuity of compact sphere averages, radial-weight polar integration,
weighted ball integration by parts with a `C¹` quadratic cutoff, radial-moment boundary
recovery, and Gauss' divergence formula `gauss_ball` on open balls in `ℝ³`.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace LiebOxford.Blueprint.OneSided.A

noncomputable section

abbrev Sphere := Metric.sphere (0 : R3) 1

theorem continuous_sphere_integral {X E : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → Sphere → E}
    (hf : Continuous f.uncurry) : Continuous (fun x => ∫ ω, f x ω ∂unitSphereMeasure) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := unitSphereMeasure) hf
      (isCompact_univ (X := Sphere))

theorem polar_weight {f : R3 → ℝ} (hf : Continuous f) {g : ℝ → ℝ} (hg : Continuous g)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ z in Metric.ball (0 : R3) t, g ‖z‖ * f z) =
    4 * Real.pi * ∫ r in (0 : ℝ)..t, g r * (r ^ 2 * ∫ ω : Sphere, f (r • ω.1) ∂unitSphereMeasure) := by
  rw [integral_ball_polar_R3 (f := fun z => g ‖z‖ * f z) ht (integrableOn_ball_of_continuous ((hg.comp continuous_norm).mul hf) 0 t)]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  have hr₀ : 0 ≤ r := (uIcc_of_le ht ▸ hr : r ∈ Icc 0 t).1
  simp only [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr₀, integral_const_mul]
  ring

private theorem hasFDerivAt_pos_sq (x : ℝ) :
    HasFDerivAt (fun u : ℝ => (max 0 u) ^ 2) ((2 * max 0 x) • ContinuousLinearMap.id ℝ ℝ) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le, mul_zero, zero_smul]
    apply (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with u hu
    simp [max_eq_left hu.le]
  · simp only [max_self, mul_zero, zero_smul]
    rw [hasFDerivAt_iff_tendsto]
    refine squeeze_zero (g := fun u : ℝ => ‖u‖) (fun _ => by positivity) (fun u => ?_) ?_
    · have hnorm : ‖(max 0 u) ^ 2 - (max 0 (0 : ℝ)) ^ 2 - (0 : ℝ →L[ℝ] ℝ) (u - 0)‖ =
          (max 0 u) ^ 2 := by
        simp [Real.norm_of_nonneg (sq_nonneg _)]
      rw [hnorm, sub_zero]
      by_cases hu : u = 0
      · subst hu; simp
      · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hm : max 0 u ≤ ‖u‖ := max_le (norm_nonneg u) (Real.le_norm_self u)
        have hsq : (max 0 u) ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hm 2
        calc
          ‖u‖⁻¹ * (max 0 u) ^ 2 ≤ ‖u‖⁻¹ * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = ‖u‖ := by field_simp [hpos.ne']
    · simpa using (continuous_norm (E := ℝ)).continuousAt.tendsto (x := (0 : ℝ))
  · rw [max_eq_right hx.le]
    refine (((hasFDerivAt_id (𝕜 := ℝ) x).mul (hasFDerivAt_id (𝕜 := ℝ) x)).congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [lt_mem_nhds hx] with u hu
      simp [max_eq_right hu.le, sq]
    · ext
      simp
      ring

/-- The radial weight and its first derivative vanish on the boundary, so the
whole-space formula localizes exactly, even for a noncompact test function. -/
theorem weighted_ball_ibp {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (v : R3)
    {t : ℝ} (ht : 0 < t) :
    (∫ z in Metric.ball (0 : R3) t, (t ^ 2 - ‖z‖ ^ 2) ^ 2 * fderiv ℝ φ z v) =
    4 * ∫ z in Metric.ball (0 : R3) t,
      (t ^ 2 - ‖z‖ ^ 2) * (φ z * inner ℝ z v) := by
  let w (z : R3) := max 0 (t ^ 2 - ‖z‖ ^ 2)
  let k (z : R3) := (w z) ^ 2
  have hφc : Continuous φ := hφ.continuous
  have cw : Continuous w := by show Continuous (fun z : R3 => max 0 (t ^ 2 - ‖z‖ ^ 2)); fun_prop
  have ck : Continuous k := by show Continuous (fun z : R3 => (w z) ^ 2); fun_prop
  have cd : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hin (z : R3) (hz : z ∈ Metric.ball (0 : R3) t) : w z = t ^ 2 - ‖z‖ ^ 2 := by
    have hn : ‖z‖ < t := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hn.le 2))
  have hout (z : R3) (hz : z ∉ Metric.ball (0 : R3) t) : w z = 0 := by
    have hn : t ≤ ‖z‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hz
    exact max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ ht.le hn 2))
  have hsub (z : R3) : HasFDerivAt (fun x : R3 => t ^ 2 - ‖x‖ ^ 2) (-(2 • innerSL ℝ z)) z := by
    refine (((hasFDerivAt_const (t ^ 2) z).sub
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by simp)).congr_fderiv (by simp)
  have hk (z : R3) : HasFDerivAt k ((-4 * w z) • innerSL ℝ z) z := by
    refine (((hasFDerivAt_pos_sq (t ^ 2 - ‖z‖ ^ 2)).comp z (hsub z)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)).congr_fderiv ?_
    ext u
    simp [w, two_smul]
    ring
  have dk (z : R3) : fderiv ℝ k z v = -4 * w z * inner ℝ z v := by
    rw [(hk z).fderiv]
    simp
  have hcomp : HasCompactSupport w := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0 : R3) t) Metric.isClosed_closedBall
    exact fun z hz => hout z (fun h => hz (Metric.ball_subset_closedBall h))
  have c₁ : Continuous (fun z => w z * (φ z * inner ℝ z v)) := by fun_prop
  have int₁ : Integrable (fun z => w z * (φ z * inner ℝ z v)) volume :=
    c₁.integrable_of_hasCompactSupport hcomp.mul_right
  have hcompk : HasCompactSupport k := hcomp.comp_left (g := fun u : ℝ => u ^ 2) (by norm_num)
  have c₂ : Continuous (fun z => k z * fderiv ℝ φ z v) := by fun_prop
  have int₂ : Integrable (fun z => k z * fderiv ℝ φ z v) volume :=
    c₂.integrable_of_hasCompactSupport hcompk.mul_right
  have c₃ : Continuous (fun z => k z * φ z) := by fun_prop
  have int₃ : Integrable (fun z => k z * φ z) volume :=
    c₃.integrable_of_hasCompactSupport hcompk.mul_right
  have prod_eq (z : R3) : fderiv ℝ k z v * φ z = (-4) * (w z * (φ z * inner ℝ z v)) := by
    rw [dk]; ring
  have ibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := (volume : Measure R3)) (f := k) (g := φ) (v := v)
    (by simpa only [smul_eq_mul, prod_eq] using int₁.const_mul (-4))
    (by simpa only [smul_eq_mul] using int₂)
    (by simpa only [smul_eq_mul] using int₃)
    (fun z _ => (hk z).differentiableAt) (fun z _ => hφ.differentiable one_ne_zero z)
  simp only [smul_eq_mul, prod_eq, integral_const_mul] at ibp
  calc
    _ = ∫ z in Metric.ball (0 : R3) t, k z * fderiv ℝ φ z v :=
      setIntegral_congr_fun measurableSet_ball (fun z hz => by rw [show k z = _ from congrArg (· ^ 2) (hin z hz)])
    _ = ∫ z : R3, k z * fderiv ℝ φ z v := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by simp [k, hout z hz])
    _ = 4 * ∫ z : R3, w z * (φ z * inner ℝ z v) := by linarith
    _ = 4 * ∫ z in Metric.ball (0 : R3) t, w z * (φ z * inner ℝ z v) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hout z hz, zero_mul])]
    _ = _ := by
      rw [setIntegral_congr_fun measurableSet_ball (fun z hz => by rw [hin z hz])]

private def moment (k : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, r ^ k * f r

private theorem moment_deriv (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (moment k f) (t ^ k * f t) t :=
  (((continuous_id.pow k).mul hf).integral_hasStrictDerivAt 0 t).hasDerivAt

private theorem weight_one {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    (∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) * f r) =
      t ^ 2 * moment 0 f t - moment 2 f t := by
  simp only [moment, pow_zero, one_mul, sub_mul]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · exact (continuous_const.mul hf).intervalIntegrable _ _
  · exact ((continuous_id.pow 2).mul hf).intervalIntegrable _ _

private theorem weight_two {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    (∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ 2 * f r) =
      t ^ 4 * moment 0 f t - 2 * t ^ 2 * moment 2 f t + moment 4 f t := by
  have e (r : ℝ) : (t ^ 2 - r ^ 2) ^ 2 * f r =
      (t ^ 4 * f r - (2 * t ^ 2) * (r ^ 2 * f r)) + r ^ 4 * f r := by ring
  simp only [e, moment, pow_zero, one_mul]
  have c₁ : Continuous (fun r => t ^ 4 * f r) := continuous_const.mul hf
  have c₂ : Continuous (fun r : ℝ => (2 * t ^ 2) * (r ^ 2 * f r)) :=
    continuous_const.mul ((continuous_id.pow 2).mul hf)
  have c₃ : Continuous (fun r : ℝ => r ^ 4 * f r) := (continuous_id.pow 4).mul hf
  have c₁₂ : Continuous (fun r => t ^ 4 * f r - (2 * t ^ 2) * (r ^ 2 * f r)) := c₁.sub c₂
  rw [intervalIntegral.integral_add (c₁₂.intervalIntegrable _ _)
    (c₃.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- A weighted radial integration-by-parts identity at all positive radii
determines the ordinary ball integral at each positive radius. -/
theorem radial_moments_boundary {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t : ℝ, 0 < t →
      (∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ 2 * a r) =
      4 * ∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) * b r) {t : ℝ} (ht : 0 < t) :
    t * (∫ r in (0 : ℝ)..t, a r) = b t := by
  have h₁ (x : ℝ) (hx : 0 < x) : x ^ 2 * moment 0 a x - moment 2 a x =
      2 * moment 0 b x := by
    have e : (fun s => s ^ 4 * moment 0 a s - 2 * s ^ 2 * moment 2 a s + moment 4 a s)
        =ᶠ[𝓝 x] (fun s => 4 * (s ^ 2 * moment 0 b s - moment 2 b s)) := by
      filter_upwards [lt_mem_nhds hx] with s hs
      simpa only [weight_one hb, weight_two ha] using h s hs
    have d₁ := ((hasDerivAt_id x).pow 4).mul (moment_deriv 0 ha x)
    have d₂ := (((hasDerivAt_id x).pow 2).const_mul 2).mul (moment_deriv 2 ha x)
    have dl := (d₁.sub d₂).add (moment_deriv 4 ha x)
    have dr := ((((hasDerivAt_id x).pow 2).mul (moment_deriv 0 hb x)).sub
      (moment_deriv 2 hb x)).const_mul 4
    have d := (dl.congr_of_eventuallyEq e.symm).unique dr
    simp only [Pi.pow_apply, id_eq, pow_zero, one_mul] at d
    apply mul_left_cancel₀ (show (4 : ℝ) * x ≠ 0 by positivity)
    linear_combination d
  have e : (fun s => s ^ 2 * moment 0 a s - moment 2 a s) =ᶠ[𝓝 t]
      (fun s => 2 * moment 0 b s) := (lt_mem_nhds ht).mono (fun s hs => h₁ s hs)
  have dl := (((hasDerivAt_id t).pow 2).mul (moment_deriv 0 ha t)).sub (moment_deriv 2 ha t)
  have d := (dl.congr_of_eventuallyEq e.symm).unique ((moment_deriv 0 hb t).const_mul 2)
  simp only [moment, Pi.pow_apply, id_eq, pow_zero, one_mul] at d
  linear_combination d / 2

/-- Gauss' formula for a directional derivative on a three-dimensional ball. -/
theorem gauss_ball : GaussBallStatement := by
  intro φ hφ t ht v
  let D (z : R3) := fderiv ℝ φ z v
  let a (r : ℝ) := r ^ 2 * ∫ ω : Sphere, D (r • ω.1) ∂unitSphereMeasure
  let B (r : ℝ) := ∫ ω : Sphere, φ (r • ω.1) * inner ℝ ω.1 v ∂unitSphereMeasure
  have cD : Continuous D := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ca : Continuous a := (continuous_id.pow 2).mul (continuous_sphere_integral
    (cD.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))))
  have cB : Continuous B := continuous_sphere_integral
    ((hφ.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).mul
      ((continuous_subtype_val.comp continuous_snd).inner continuous_const))
  have h (s : ℝ) (hs : 0 < s) :
      (∫ r in (0 : ℝ)..s, (s ^ 2 - r ^ 2) ^ 2 * a r) =
      4 * ∫ r in (0 : ℝ)..s, (s ^ 2 - r ^ 2) * (r ^ 3 * B r) := by
    have e := weighted_ball_ibp hφ v hs
    change (∫ z in Metric.ball (0 : R3) s, (s ^ 2 - ‖z‖ ^ 2) ^ 2 * D z) = _ at e
    have cg : Continuous (fun r : ℝ => s ^ 2 - r ^ 2) := continuous_const.sub (continuous_id.pow 2)
    rw [polar_weight (f := D) (g := fun r => (s ^ 2 - r ^ 2) ^ 2) cD (cg.pow 2) hs.le,
      polar_weight (f := fun z => φ z * inner ℝ z v) (g := fun r => s ^ 2 - r ^ 2)
        (hφ.continuous.mul (continuous_id.inner continuous_const)) cg hs.le] at e
    have av (r : ℝ) : (∫ ω : Sphere, φ (r • ω.1) * inner ℝ (r • ω.1) v ∂unitSphereMeasure) =
        r * B r := by
      dsimp only [B]
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (fun ω => by dsimp only; rw [real_inner_smul_left]; ring))
    simp only [av] at e
    have er (r : ℝ) : r ^ 2 * (r * B r) = r ^ 3 * B r := by ring
    simp only [er] at e
    apply mul_left_cancel₀ (show (4 : ℝ) * Real.pi ≠ 0 by positivity)
    rw [mul_left_comm (4 * Real.pi) 4]
    exact e
  have key := radial_moments_boundary ca ((continuous_id.pow 3).mul cB) h ht
  rw [integral_ball_polar_R3 ht.le (integrableOn_ball_of_continuous cD 0 t)]
  change 4 * Real.pi * (∫ r in (0 : ℝ)..t, a r) = 4 * Real.pi * t ^ 2 * B t
  have v₁ : (∫ r in (0 : ℝ)..t, a r) = t ^ 2 * B t := by
    apply mul_left_cancel₀ ht.ne'
    calc _ = t ^ 3 * B t := key
         _ = _ := by ring
  rw [v₁]; ring

end

end LiebOxford.Blueprint.OneSided.A
