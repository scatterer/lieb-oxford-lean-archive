import LO1486_A_Gauss
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Ball-Mass Differential Calculus and Joint Regularity

Proves parameter differentiation under compact-range integrals, spatial and radial derivatives of
`ballMass`, `flux`, and `dipole`, the Euler–Poisson–Darboux equation (`ballMass_calculus`), and
joint `C⁴` regularity with uniform finite-slab spatial support (`ballMass_regularity`).
-/

open MeasureTheory Set Filter Metric
open scoped BigOperators Gradient Topology Pointwise
open LiebOxford.BlueprintVerify.StoppingRadiusReduction (ballMass)

namespace LiebOxford.Blueprint.OneSided.A

noncomputable section

section CompactIntegral

variable {X Z E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
variable [PseudoMetricSpace Z] [T2Space Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ] {k : Set Z}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [SecondCountableTopology Z] [NormedSpace ℝ E] in
private theorem integrable_on_range {f : Z → E} (hf : Continuous f)
    (hk : IsCompact k) (hm : ∀ᵐ z ∂μ, z ∈ k) : Integrable f μ := by
  have h := hf.continuousOn.integrableOn_compact (μ := μ) hk
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] using h

theorem hasFDerivAt_compact_integral {F : X × Z → E} {D : X × Z → X →L[ℝ] E}
    (hk : IsCompact k) (hm : ∀ᵐ z ∂μ, z ∈ k)
    (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ x z, HasFDerivAt (fun u => F (u, z)) (D (x, z)) x) (x : X) :
    HasFDerivAt (fun u => ∫ z, F (u, z) ∂μ) (∫ z, D (x, z) ∂μ) x := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod hk).exists_bound_of_continuousOn hD.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun u z => D (u, z))
    (bound := fun _ => C) (ball_mem_nhds x zero_lt_one)
  · exact .of_forall fun u => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact integrable_on_range (hF.comp (continuous_const.prodMk continuous_id)) hk hm
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hm] with z hz u hu using hC (u, z) ⟨ball_subset_closedBall hu, hz⟩
  · exact integrable_const _
  · exact .of_forall fun z u _ => hd u z

/-- Parameter smoothness under a compact-range integral. -/
theorem contDiff_compact_integral (n : ℕ) (hk : IsCompact k) (hm : ∀ᵐ z ∂μ, z ∈ k)
    {j : Z → R3} (hj : Continuous j) {F : X × R3 → E} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (fun x => ∫ z, F (x, j z) ∂μ) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    have hc : Continuous (fun p : X × Z => F (p.1, j p.2)) :=
      hF.continuous.comp (continuous_fst.prodMk (hj.comp continuous_snd))
    simpa only [Measure.restrict_eq_self_of_ae_mem hm] using
      (continuous_parametric_integral_of_continuous (μ := μ) (f := fun x z => F (x, j z)) hc hk)
  | succ n ih =>
    let D (p : X × R3) := (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X R3)
    have hD : ContDiff ℝ n D := (hF.fderiv_right (m := (n : ℕ)) (by simp)).clm_comp contDiff_const
    have hf : Differentiable ℝ F := hF.differentiable (by simp)
    have hd (x : X) : HasFDerivAt (fun u => ∫ z, F (u, j z) ∂μ) (∫ z, D (x, j z) ∂μ) x := by
      apply hasFDerivAt_compact_integral (F := fun p : X × Z => F (p.1, j p.2))
        (D := fun p : X × Z => D (p.1, j p.2)) hk hm
      · exact hF.continuous.comp (continuous_fst.prodMk (hj.comp continuous_snd))
      · exact hD.continuous.comp (continuous_fst.prodMk (hj.comp continuous_snd))
      · exact fun u z => (hf (u, j z)).hasFDerivAt.comp u (hasFDerivAt_prodMk_left u (j z))
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    have he := funext (fun x => (hd x).fderiv)
    rw [he]
    exact ih hD

end CompactIntegral

theorem ballMass_fixed (h : R3 → ℝ) (y : R3) (t : ℝ) :
    ballMass h y t = ∫ z in ball (0 : R3) t, h (y + z) := by
  have e := (measurePreserving_add_left (volume : Measure R3) y).setIntegral_preimage_emb
    (Homeomorph.addLeft y).measurableEmbedding h (ball y t)
  simpa only [ballMass, preimage_add_ball, sub_self] using e.symm

theorem ballMass_unit (h : R3 → ℝ) (y : R3) {t : ℝ} (ht : 0 < t) :
    ballMass h y t = t ^ 3 * ∫ z in ball (0 : R3) 1, h (y + t • z) := by
  rw [ballMass_fixed, Measure.setIntegral_comp_smul_of_pos (volume : Measure R3)
    (fun z => h (y + z)) (ball (0 : R3) 1) ht, _root_.smul_ball ht.ne',
    smul_zero, Real.norm_of_nonneg ht.le, mul_one]
  simp [smul_eq_mul, ht.ne']

theorem ballMass_radius {h : R3 → ℝ} (hh : Continuous h) (y : R3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ballMass h y s) (flux h y t) t := by
  let a (r : ℝ) := r ^ 2 * ∫ ω : Sphere, h (y + r • ω.1) ∂unitSphereMeasure
  have ca : Continuous a := (continuous_id.pow 2).mul (continuous_sphere_integral
    (hh.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))))
  have hf := ((ca.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul (4 * Real.pi)
  have he : (fun s => ballMass h y s) =ᶠ[𝓝 t] (fun s => 4 * Real.pi * ∫ r in (0 : ℝ)..s, a r) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [ballMass_fixed, integral_ball_polar_R3 (f := fun z => h (y + z)) hs.le
      (integrableOn_ball_of_continuous (hh.comp (continuous_const.add continuous_id)) 0 s)]
  exact (hf.congr_of_eventuallyEq he).congr_deriv (by simp only [a, flux, mul_assoc])

theorem sphere_integrable {E : Type*} [NormedAddCommGroup E] {f : Sphere → E}
    (hf : Continuous f) : Integrable f unitSphereMeasure := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hf.continuousOn.integrableOn_compact (μ := unitSphereMeasure) (isCompact_univ (X := Sphere))

theorem norm_dipole_le_flux {h : R3 → ℝ} (hn : ∀ z, 0 ≤ h z) (y : R3) (t : ℝ) :
    ‖dipole h y t‖ ≤ flux h y t := by
  have c : 0 ≤ 4 * Real.pi * t ^ 2 := by positivity
  rw [dipole, flux, norm_smul, Real.norm_of_nonneg c]
  apply mul_le_mul_of_nonneg_left _ c
  calc _ ≤ ∫ ω : Sphere, ‖h (y + t • ω.1) • ω.1‖ ∂unitSphereMeasure := norm_integral_le_integral_norm _
       _ = _ := by simp only [norm_smul, Real.norm_of_nonneg (hn _), norm_eq_of_mem_sphere, mul_one]

theorem translate_deriv {h : R3 → ℝ} (hh : ContDiff ℝ 1 h) (x z : R3) :
    HasFDerivAt (fun u => h (u + z)) (fderiv ℝ h (x + z)) x :=
  (((hh.differentiable one_ne_zero (x + z)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const z)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => rfl)).congr_fderiv (ContinuousLinearMap.comp_id _)

theorem dipole_inner {h : R3 → ℝ} (hh : Continuous h) (y v : R3) (t : ℝ) :
    inner ℝ (dipole h y t) v = 4 * Real.pi * t ^ 2 *
      ∫ ω : Sphere, h (y + t • ω.1) * inner ℝ ω.1 v ∂unitSphereMeasure := by
  have hi := sphere_integrable (f := fun ω : Sphere => h (y + t • ω.1) • ω.1) (by fun_prop)
  rw [dipole, real_inner_smul_left, real_inner_comm v _, ← integral_inner hi v]
  congr 1
  exact integral_congr_ae (ae_of_all _ (fun ω => by dsimp only; rw [real_inner_smul_right, real_inner_comm ω.1 v]))

/-- Gauss in a translated ball, expressed as a scalar projection of the dipole. -/
theorem dipole_inner_ballMass (hg : GaussBallStatement) {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (y v : R3) {t : ℝ} (ht : 0 < t) :
    inner ℝ (dipole h y t) v = ballMass (fun z => fderiv ℝ h z v) y t := by
  rw [dipole_inner hh.continuous, ballMass_fixed]
  have he := hg (φ := fun z => h (y + z)) (hh.comp (contDiff_const.add contDiff_id)) ht v
  rw [← he]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  have hd : HasFDerivAt (fun u => h (y + u)) (fderiv ℝ h (y + z)) z :=
    (((hh.differentiable one_ne_zero (y + z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_add y)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)).congr_fderiv (ContinuousLinearMap.comp_id _)
  exact congrArg (fun L : R3 →L[ℝ] ℝ => L v) hd.fderiv

theorem ballMass_center (hg : GaussBallStatement) {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (y : R3) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (fun u => ballMass h u t) (innerSL ℝ (dipole h y t)) y := by
  have : IsFiniteMeasure ((volume : Measure R3).restrict (ball 0 t)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hd := hh.continuous_fderiv one_ne_zero
  have hm : ∀ᵐ z : R3 ∂volume.restrict (ball 0 t), z ∈ closedBall (0 : R3) t :=
    (ae_restrict_mem measurableSet_ball).mono fun _ hz => ball_subset_closedBall hz
  have hf := hasFDerivAt_compact_integral (F := fun p : R3 × R3 => h (p.1 + p.2))
    (D := fun p => fderiv ℝ h (p.1 + p.2)) (isCompact_closedBall (0 : R3) t) hm
    (hh.continuous.comp (continuous_fst.add continuous_snd)) (hd.comp (continuous_fst.add continuous_snd))
    (translate_deriv hh) y
  simp only [ballMass_fixed]
  apply hf.congr_fderiv
  ext1 v
  have hi : IntegrableOn (fun z => fderiv ℝ h (y + z)) (ball 0 t) volume :=
    ((hd.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : R3) t)).mono_set ball_subset_closedBall
  rw [ContinuousLinearMap.integral_apply hi, innerSL_apply_apply, dipole_inner_ballMass hg hh y v ht,
    ballMass_fixed]

theorem flux_center {h : R3 → ℝ} (hh : ContDiff ℝ 1 h) (y : R3) (t : ℝ) :
    HasFDerivAt (fun u => flux h u t)
      ((4 * Real.pi * t ^ 2) • ∫ ω : Sphere, fderiv ℝ h (y + t • ω.1) ∂unitSphereMeasure) y := by
  have ca : Continuous (fun p : R3 × Sphere => p.1 + t • p.2.1) := by fun_prop
  have hf := hasFDerivAt_compact_integral (F := fun p : R3 × Sphere => h (p.1 + t • p.2.1))
    (D := fun p => fderiv ℝ h (p.1 + t • p.2.1)) isCompact_univ
    (ae_of_all unitSphereMeasure (fun _ => mem_univ _)) (hh.continuous.comp ca)
    ((hh.continuous_fderiv one_ne_zero).comp ca) (fun u ω => translate_deriv hh u (t • ω.1)) y
  exact hf.const_smul (4 * Real.pi * t ^ 2)

theorem flux_center_apply {h : R3 → ℝ} (hh : ContDiff ℝ 1 h) (y v : R3) (t : ℝ) :
    fderiv ℝ (fun u => flux h u t) y v = flux (fun z => fderiv ℝ h z v) y t := by
  rw [(flux_center hh y t).fderiv, smul_apply,
    ContinuousLinearMap.integral_apply, smul_eq_mul, flux]
  exact sphere_integrable ((hh.continuous_fderiv one_ne_zero).comp (by fun_prop))

/-- Translating the density differentiates the vector moment in every spatial direction. -/
theorem dipole_center_apply {h : R3 → ℝ} (hh : ContDiff ℝ 1 h) (y v : R3) (t : ℝ) :
    fderiv ℝ (fun u => dipole h u t) y v = dipole (fun z => fderiv ℝ h z v) y t := by
  let D (p : R3 × Sphere) := (fderiv ℝ h (p.1 + t • p.2.1)).smulRight p.2.1
  have ca : Continuous (fun p : R3 × Sphere => p.1 + t • p.2.1) := by fun_prop
  have cD : Continuous D := ((ContinuousLinearMap.smulRightL ℝ R3 R3).continuous.comp
    ((hh.continuous_fderiv one_ne_zero).comp ca)).clm_apply (continuous_subtype_val.comp continuous_snd)
  have hd := hasFDerivAt_compact_integral (F := fun p : R3 × Sphere => h (p.1 + t • p.2.1) • p.2.1)
    (D := D) isCompact_univ (ae_of_all unitSphereMeasure fun _ => mem_univ _)
    (by have := hh.continuous; fun_prop)
    cD (fun u ω => (translate_deriv hh u (t • ω.1)).smul_const ω.1) y
  have d : HasFDerivAt (fun u => dipole h u t)
      ((4 * Real.pi * t ^ 2) • ∫ ω : Sphere, D (y, ω) ∂unitSphereMeasure) y := hd.const_smul (4 * Real.pi * t ^ 2)
  have hi : Integrable (fun ω : Sphere => D (y, ω)) unitSphereMeasure :=
    sphere_integrable (cD.comp (continuous_const.prodMk continuous_id))
  rw [d.fderiv, smul_apply, ContinuousLinearMap.integral_apply hi]
  rfl

private theorem trace_rank_one (L : R3 →L[ℝ] ℝ) (z : R3) :
    (∑ i : Fin 3, L (EuclideanSpace.single i (1 : ℝ)) *
      inner ℝ z (EuclideanSpace.single i (1 : ℝ))) = L z := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' z)
  calc
    _ = ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ)) z * L (EuclideanSpace.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (EuclideanSpace.single i (1 : ℝ)) z, mul_comm]
    _ = _ := by
      simpa only [map_sum, map_smul, EuclideanSpace.basisFun_apply, smul_eq_mul] using h

theorem divergence_dipole {h : R3 → ℝ} (hh : ContDiff ℝ 1 h) (y : R3) (t : ℝ) :
    (∑ i : Fin 3, inner ℝ (fderiv ℝ (fun u => dipole h u t) y (EuclideanSpace.single i (1 : ℝ)))
      (EuclideanSpace.single i (1 : ℝ))) =
    4 * Real.pi * t ^ 2 * ∫ ω : Sphere, fderiv ℝ h (y + t • ω.1) ω.1 ∂unitSphereMeasure := by
  let e (i : Fin 3) : R3 := EuclideanSpace.single i 1
  let K (i : Fin 3) (ω : Sphere) := fderiv ℝ h (y + t • ω.1) (e i) * inner ℝ ω.1 (e i)
  have ca : Continuous (fun ω : Sphere => y + t • ω.1) := by fun_prop
  have ci (i : Fin 3) : Integrable (K i) unitSphereMeasure := sphere_integrable
    ((((hh.continuous_fderiv one_ne_zero).comp ca).clm_apply continuous_const).mul
      (continuous_subtype_val.inner continuous_const))
  calc
    _ = ∑ i : Fin 3, (4 * Real.pi * t ^ 2) * ∫ ω, K i ω ∂unitSphereMeasure := by
      apply Finset.sum_congr rfl
      intro i _
      rw [dipole_center_apply hh, dipole_inner ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const)]
    _ = _ := by
      rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => ci i)]
      congr 1
      exact integral_congr_ae (ae_of_all _ (fun ω => trace_rank_one _ ω.1))

private theorem sphere_mean_radius {h : R3 → ℝ} (hh : ContDiff ℝ 1 h) (y : R3) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω : Sphere, h (y + s • ω.1) ∂unitSphereMeasure)
      (∫ ω : Sphere, fderiv ℝ h (y + t • ω.1) ω.1 ∂unitSphereMeasure) t := by
  let D (p : ℝ × Sphere) := fderiv ℝ h (y + p.1 • p.2.1) p.2.1
  have ca : Continuous (fun p : ℝ × Sphere => y + p.1 • p.2.1) :=
    continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have cD : Continuous D := ((hh.continuous_fderiv one_ne_zero).comp ca).clm_apply
    (continuous_subtype_val.comp continuous_snd)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod (isCompact_univ (X := Sphere))).exists_bound_of_continuousOn
    cD.continuousOn
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := unitSphereMeasure)
    (F := fun s (ω : Sphere) => h (y + s • ω.1)) (F' := fun s ω => D (s, ω))
    (bound := fun _ => C) (ball_mem_nhds t zero_lt_one) _ _ _ _ (integrable_const _) _).2
  · exact .of_forall fun s => ((hh.continuous.comp ca).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact sphere_integrable ((hh.continuous.comp ca).comp (continuous_const.prodMk continuous_id))
  · exact (cD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact .of_forall fun ω s hs => hC (s, ω) ⟨ball_subset_closedBall hs, mem_univ _⟩
  · refine .of_forall fun ω s _ => ?_
    have dl : HasDerivAt (fun r : ℝ => y + r • ω.1) ω.1 s := by
      simpa using ((hasDerivAt_id s).smul_const ω.1).const_add y
    exact (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s dl

theorem flux_epd {h : R3 → ℝ} (hh : ContDiff ℝ 1 h) (y : R3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => flux h y s) (2 * flux h y t / t +
      ∑ i : Fin 3, inner ℝ (fderiv ℝ (fun u => dipole h u t) y (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ))) t := by
  have dp : HasDerivAt (fun s : ℝ => 4 * Real.pi * s ^ 2) (8 * Real.pi * t) t := by
    apply (((hasDerivAt_id t).pow 2).const_mul (4 * Real.pi)).congr_deriv
    simp
    ring
  apply (dp.mul (sphere_mean_radius hh y t)).congr_deriv
  rw [divergence_dipole hh]
  dsimp only [flux]
  field_simp
  ring

private theorem smooth_ball_argument {n : ℕ} {h : R3 → ℝ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun p : (R3 × ℝ) × R3 => h (p.1.1 + p.1.2 • p.2)) := by
  exact hh.comp ((contDiff_fst.comp contDiff_fst).add
    ((contDiff_snd.comp contDiff_fst).smul contDiff_snd))

theorem flux_smooth {n : ℕ} {h : R3 → ℝ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun p : R3 × ℝ => flux h p.1 p.2) := by
  apply (contDiff_const.mul (contDiff_snd.pow 2)).mul
  exact contDiff_compact_integral n (isCompact_univ (X := Sphere))
    (ae_of_all unitSphereMeasure fun _ => mem_univ _) continuous_subtype_val (smooth_ball_argument hh)

theorem dipole_smooth {n : ℕ} {h : R3 → ℝ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun p : R3 × ℝ => dipole h p.1 p.2) := by
  apply (contDiff_const.mul (contDiff_snd.pow 2)).smul
  have hf : ContDiff ℝ n (fun p : (R3 × ℝ) × R3 => h (p.1.1 + p.1.2 • p.2) • p.2) :=
    (smooth_ball_argument hh).smul contDiff_snd
  exact contDiff_compact_integral n (isCompact_univ (X := Sphere))
    (ae_of_all unitSphereMeasure fun _ => mem_univ _) continuous_subtype_val hf

theorem ballMass_smooth_pos {n : ℕ} {h : R3 → ℝ} (hh : ContDiff ℝ n h) :
    ContDiffOn ℝ n (fun p : R3 × ℝ => ballMass h p.1 p.2) {p | 0 < p.2} := by
  have : IsFiniteMeasure ((volume : Measure R3).restrict (ball 0 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hm : ∀ᵐ z : R3 ∂volume.restrict (ball 0 1), z ∈ closedBall (0 : R3) 1 :=
    (ae_restrict_mem measurableSet_ball).mono fun _ hz => ball_subset_closedBall hz
  have hd : ContDiff ℝ n (fun p : R3 × ℝ => ∫ z in ball (0 : R3) 1, h (p.1 + p.2 • z)) :=
    contDiff_compact_integral n (isCompact_closedBall (0 : R3) 1) hm continuous_id (smooth_ball_argument hh)
  apply ((contDiff_snd.pow 3).mul hd).contDiffOn.congr
  exact fun p hp => ballMass_unit h p.1 hp

/-- Each scalar projection of the dipole is the ball mass of a directional derivative;
the radius FTC and spatial derivative of the flux identify its time derivative. -/
theorem dipole_radius (hg : GaussBallStatement) {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (y : R3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => dipole h y s) (∇ (fun u => flux h u t) y) t := by
  have harg : ContDiff ℝ (1 : ℕ) (fun p : ℝ × R3 => h (y + p.1 • p.2) • p.2) :=
    ((hh.of_le (by simp)).comp ((contDiff_const (c := y)).add (contDiff_fst.smul contDiff_snd))).smul contDiff_snd
  have hint_cd : ContDiff ℝ (1 : ℕ) (fun s : ℝ =>
      ∫ ω : Sphere, h (y + s • ω.1) • ω.1 ∂unitSphereMeasure) :=
    contDiff_compact_integral 1 (isCompact_univ (X := Sphere))
      (ae_of_all unitSphereMeasure fun _ => mem_univ _) continuous_subtype_val harg
  have hcoef : ContDiff ℝ (1 : ℕ) (fun s : ℝ => 4 * Real.pi * s ^ 2) := by fun_prop
  have hc : ContDiff ℝ (1 : ℕ) (fun s => dipole h y s) := hcoef.smul hint_cd
  have hd := (hc.differentiable (by simp) t).hasDerivAt
  apply hd.congr_deriv
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, flux_center_apply hh]
  have hp : (fun s => inner ℝ (dipole h y s) v) =ᶠ[𝓝 t]
      (fun s => ballMass (fun z => fderiv ℝ h z v) y s) :=
    (lt_mem_nhds ht).mono fun s hs => dipole_inner_ballMass hg hh y v hs
  have hs := hd.inner ℝ (hasDerivAt_const t v)
  have hs' := (hs.congr_of_eventuallyEq hp.symm).unique
    (ballMass_radius ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const) y ht)
  simpa only [inner_zero_right, zero_add] using hs'

theorem ballMass_calculus : BallMassCalculusStatement := by
  intro h hh y t ht
  have hc : ContDiff ℝ 1 h := hh.smooth.of_le (by norm_num)
  exact ⟨ballMass_radius hh.smooth.continuous y ht, ballMass_center gauss_ball hc y ht,
    norm_dipole_le_flux hh.nonneg y t, dipole_radius gauss_ball hc y ht, flux_epd hc y ht⟩

theorem ballMass_slab {h : R3 → ℝ} (hc : HasCompactSupport h) (T : ℝ) (hT : 0 ≤ T) :
    ∃ R : ℝ, 0 < R ∧ ∀ (y : R3) (t : ℝ), t ∈ Icc 0 T → R ≤ ‖y‖ →
      ballMass h y t = 0 ∧ flux h y t = 0 ∧ dipole h y t = 0 := by
  obtain ⟨S, hS, hs⟩ := hc.isCompact.isBounded.subset_ball_lt 0 (0 : R3)
  refine ⟨S + T, by linarith, ?_⟩
  intro y t ht hy
  have hz (z : R3) (hd : ‖z‖ ≤ t) : h (y + z) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb : ‖y + z‖ < S := by simpa only [mem_ball, dist_zero_right] using hs hmem
    have he := norm_sub_le (y + z) z
    rw [add_sub_cancel_right] at he
    linarith [ht.2]
  have hsph (ω : Sphere) : h (y + t • ω.1) = 0 :=
    hz _ (by simp [norm_smul, Real.norm_of_nonneg ht.1, norm_eq_of_mem_sphere])
  refine ⟨?_, ?_, ?_⟩
  · rw [ballMass_fixed]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun z hmem => hz z
      (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hmem)))
  · simp [flux, hsph]
  · simp [dipole, hsph]

theorem ballMass_regularity : BallMassRegularityStatement := by
  intro h hh
  exact ⟨ballMass_smooth_pos (n := 4) hh.smooth, flux_smooth (n := 4) hh.smooth,
    dipole_smooth (n := 4) hh.smooth, ballMass_slab hh.compact⟩

end

end LiebOxford.Blueprint.OneSided.A
