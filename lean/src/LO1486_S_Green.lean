import LO1486_CoulombPot
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Green's Representation and Dirichlet Energy for Compact Test Potentials

Whole-space integration by parts, radial Coulomb flux identity, and the Newton representation
`coulombPot (poissonTrial q) = q` with Dirichlet energy identity for compactly supported `C²`
potentials.
-/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped BigOperators Topology Gradient
open LiebOxford.BlueprintVerify.ObstacleLift

namespace LiebOxford.Blueprint.OneSided.S

noncomputable section

lemma admissibleBg_of_continuous_compact {g : R3 → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) (hn : ∀ x, 0 ≤ g x) : AdmissibleBg g := by
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hs
  exact ⟨hn, hg.integrable_of_hasCompactSupport hs, B, fun x => (Real.le_norm_self _).trans (hB x)⟩

lemma coulombIntegrable_of_continuous_compact {g : R3 → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) : CoulombIntegrable g := by
  have hnorm : AdmissibleBg (fun z => ‖g z‖) :=
    admissibleBg_of_continuous_compact hg.norm (hs.comp_left norm_zero) (fun _ => norm_nonneg _)
  have hm : Measurable (fun p : R3 × R3 => g p.1 * g p.2 * ‖p.1 - p.2‖⁻¹) :=
    ((hg.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)).mul
      (measurable_fst.sub measurable_snd).norm.inv
  refine ⟨hg.integrable_of_hasCompactSupport hs, hnorm.coulombIntegrable.2.mono'
    hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)⟩
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]

private def derivAlong (q : R3 → ℝ) (v : R3) : R3 → ℝ := fun z => fderiv ℝ q z v

private lemma contDiff_derivAlong {q : R3 → ℝ} (hq : ContDiff ℝ 2 q) (v : R3) :
    ContDiff ℝ 1 (derivAlong q v) :=
  (hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma continuous_derivAlong {q : R3 → ℝ} (hq : ContDiff ℝ 1 q) (v : R3) :
    Continuous (derivAlong q v) :=
  (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const

private abbrev cartBasis : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

/-- Trace of the iterated Fréchet derivative in the Cartesian orthonormal basis. -/
def testLaplacian (q : R3 → ℝ) (z : R3) : ℝ :=
  ∑ i : Fin 3, derivAlong (derivAlong q (cartBasis i)) (cartBasis i) z

lemma testLaplacian_continuous {q : R3 → ℝ} (hq : ContDiff ℝ 2 q) :
    Continuous (testLaplacian q) := by
  have h (i : Fin 3) : Continuous (derivAlong (derivAlong q (cartBasis i)) (cartBasis i)) :=
    continuous_derivAlong (contDiff_derivAlong hq _) _
  have hrew : testLaplacian q = fun z =>
      derivAlong (derivAlong q (cartBasis 0)) (cartBasis 0) z +
      derivAlong (derivAlong q (cartBasis 1)) (cartBasis 1) z +
      derivAlong (derivAlong q (cartBasis 2)) (cartBasis 2) z := by
    ext z; exact Fin.sum_univ_three _
  rw [hrew]
  have := h 0; have := h 1; have := h 2
  fun_prop

lemma testLaplacian_compact {q : R3 → ℝ} (hq : HasCompactSupport q) :
    HasCompactSupport (testLaplacian q) := by
  apply HasCompactSupport.of_support_subset_isCompact hq
  intro z hz
  by_contra h
  apply hz
  unfold testLaplacian
  apply Finset.sum_eq_zero
  intro i _
  have he : tsupport (derivAlong (derivAlong q (cartBasis i)) (cartBasis i)) ⊆ tsupport q :=
    (tsupport_fderiv_apply_subset (𝕜 := ℝ) _).trans (tsupport_fderiv_apply_subset (𝕜 := ℝ) _)
  exact image_eq_zero_of_notMem_tsupport (fun hz => h (he hz))

lemma gradient_continuous {q : R3 → ℝ} (hq : ContDiff ℝ 1 q) : Continuous (∇ q) :=
  (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (hq.continuous_fderiv one_ne_zero)

lemma gradient_compact {q : R3 → ℝ} (hq : HasCompactSupport q) : HasCompactSupport (∇ q) :=
  (hq.fderiv (𝕜 := ℝ)).comp_left (map_zero (InnerProductSpace.toDual ℝ R3).symm)

lemma integral_mul_testLaplacian {q g : R3 → ℝ} (hq : ContDiff ℝ 2 q)
    (hs : HasCompactSupport q) (hg : ContDiff ℝ 1 g) :
    (∫ z : R3, g z * testLaplacian q z) =
      -∫ z : R3, inner ℝ (∇ q z) (∇ g z) := by
  let d : Fin 3 → R3 → ℝ := fun i => derivAlong q (cartBasis i)
  let v : Fin 3 → R3 := fun i => cartBasis i
  have hdc (i : Fin 3) : ContDiff ℝ 1 (d i) := contDiff_derivAlong hq _
  have hds (i : Fin 3) : HasCompactSupport (d i) := hs.fderiv_apply (𝕜 := ℝ) _
  have hdd (i : Fin 3) : Continuous (fun z => fderiv ℝ (d i) z (v i)) :=
    continuous_derivAlong (hdc i) _
  have hgd (i : Fin 3) : Continuous (fun z => fderiv ℝ g z (v i)) :=
    continuous_derivAlong hg _
  have hi₁ (i : Fin 3) : Integrable (fun z => fderiv ℝ g z (v i) * d i z) volume :=
    ((hgd i).mul (hdc i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hds i))
  have hi₂ (i : Fin 3) : Integrable (fun z => g z * fderiv ℝ (d i) z (v i)) volume :=
    (hg.continuous.mul (hdd i)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left ((hds i).fderiv_apply (𝕜 := ℝ) _))
  have hi₃ (i : Fin 3) : Integrable (fun z => g z * d i z) volume :=
    (hg.continuous.mul (hdc i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hds i))
  have hparts (i : Fin 3) :
      (∫ z : R3, g z * fderiv ℝ (d i) z (v i)) =
        -∫ z : R3, fderiv ℝ g z (v i) * d i z :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi₁ i) (hi₂ i) (hi₃ i)
      (fun z _ => hg.differentiable one_ne_zero z) (fun z _ => (hdc i).differentiable one_ne_zero z)
  calc
    (∫ z : R3, g z * testLaplacian q z) =
        ∑ i : Fin 3, ∫ z : R3, g z * fderiv ℝ (d i) z (v i) := by
      simp_rw [testLaplacian, derivAlong, Finset.mul_sum]
      exact integral_finsetSum _ (fun i _ => hi₂ i)
    _ = -(∑ i : Fin 3, ∫ z : R3, fderiv ℝ g z (v i) * d i z) := by
      simp_rw [hparts, Finset.sum_neg_distrib]
    _ = -∫ z : R3, inner ℝ (∇ q z) (∇ g z) := by
      rw [← integral_finsetSum _ (fun i _ => hi₁ i)]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change (∑ i : Fin 3, fderiv ℝ g z (v i) * d i z) = inner ℝ (∇ q z) (∇ g z)
      rw [← cartBasis.sum_inner_mul_inner (∇ q z) (∇ g z)]
      apply Finset.sum_congr rfl
      intro i _
      change _ = inner ℝ (∇ q z) (v i) * inner ℝ (v i) (∇ g z)
      rw [real_inner_comm (∇ g z) (v i),
        inner_gradient_left,
        inner_gradient_left]
      exact mul_comm _ _

lemma integrable_compact_mul_inv_sq {g : R3 → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) (y : R3) :
    Integrable (fun z => g z * (‖z - y‖ ^ 2)⁻¹) volume := by
  obtain ⟨R, hR, hsub⟩ := hs.isBounded.subset_closedBall_lt 0 y
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hs
  let k : ℝ → ℝ := (Iic R).indicator (fun r => (r ^ 2)⁻¹)
  have hk : Integrable (fun z : R3 => k ‖z‖) volume := by
    rw [integrable_fun_norm_addHaar]
    have hd : Module.finrank ℝ R3 - 1 = 2 := by simp
    rw [hd]
    have hi : Integrable (Set.indicator (Ioc (0 : ℝ) R) (fun _ => (1 : ℝ))) volume := by
      apply (integrable_indicator_iff measurableSet_Ioc).2
      exact integrableOn_const (by simp)
    refine hi.integrableOn.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : 0 < r := hr
    by_cases hrR : r ≤ R
    · rw [indicator_of_mem (show r ∈ Ioc (0 : ℝ) R from ⟨hr, hrR⟩)]
      simp [k, hrR, smul_eq_mul, pow_ne_zero 2 hr0.ne']
    · have hnot : r ∉ Ioc (0 : ℝ) R := fun hm => hrR hm.2
      have hnot' : r ∉ Iic R := hrR
      simp [k, indicator_of_notMem hnot, indicator_of_notMem hnot']
  have hm : Measurable (fun z : R3 => g z * (‖z - y‖ ^ 2)⁻¹) :=
    hg.measurable.mul (((continuous_id.sub continuous_const).norm.pow 2).measurable.inv)
  refine ((hk.comp_sub_right y).const_mul B).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  change ‖g z * (‖z - y‖ ^ 2)⁻¹‖ ≤ B * k ‖z - y‖
  by_cases hz : ‖z - y‖ ≤ R
  · change _ ≤ B * (Iic R).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖z - y‖
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      indicator_of_mem (show ‖z - y‖ ∈ Iic R from hz)]
    exact mul_le_mul_of_nonneg_right (hB z) (inv_nonneg.mpr (sq_nonneg _))
  · have hgz : g z = 0 := by
      by_contra hg'
      have hz' := hsub (subset_tsupport g hg')
      exact hz (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz')
    simp [hgz, k, indicator_of_notMem (show ‖z - y‖ ∉ Iic R from hz)]

private lemma norm_sphere (ω : Metric.sphere (0 : R3) 1) : ‖(ω : R3)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ω.property

/-- The Coulomb field paired against a compact gradient is integrable, including at the site. -/
lemma integrable_inner_gradient_coulombField {q : R3 → ℝ} (hq : ContDiff ℝ 1 q)
    (hs : HasCompactSupport q) (y : R3) :
    Integrable (fun z => inner ℝ (∇ q z) (z - y) / ‖z - y‖ ^ 3) volume := by
  let g := ∇ q
  have hg := gradient_continuous hq
  have hgs := gradient_compact hs
  have hc : Continuous (fun z : R3 => inner ℝ (g z) (z - y)) := by fun_prop
  have hm : Measurable (fun z : R3 => inner ℝ (g z) (z - y) / ‖z - y‖ ^ 3) :=
    hc.measurable.div ((continuous_id.sub continuous_const).norm.pow 3).measurable
  refine (integrable_compact_mul_inv_sq hg.norm (hgs.comp_left norm_zero) y).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h := abs_real_inner_le_norm (g z) (z - y)
  simp only [Real.norm_eq_abs, abs_div, abs_of_nonneg (show 0 ≤ ‖z - y‖ ^ 3 by positivity)]
  calc
    _ ≤ ‖g z‖ * ‖z - y‖ / ‖z - y‖ ^ 3 := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by
      by_cases hz : ‖z - y‖ = 0
      · simp [hz]
      · change ‖g z‖ * ‖z - y‖ / ‖z - y‖ ^ 3 = ‖g z‖ * (‖z - y‖ ^ 2)⁻¹
        field_simp [hz]

private lemma integral_ray_gradient {q : R3 → ℝ} (hq : ContDiff ℝ 1 q)
    (hs : HasCompactSupport q) (y : R3) :
    let U := Metric.sphere (0 : R3) 1
    let d : ℝ × U → ℝ := fun p => inner ℝ (∇ q (y + p.1 • (p.2 : R3))) (p.2 : R3)
    (∫ r in Ioi (0 : ℝ), ∫ ω : U, d (r, ω) ∂unitSphereMeasure) = -q y := by
  let U := Metric.sphere (0 : R3) 1
  let d : ℝ × U → ℝ := fun p => inner ℝ (∇ q (y + p.1 • (p.2 : R3))) (p.2 : R3)
  have hg : Continuous (∇ q) := gradient_continuous hq
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hs' : IsCompact (tsupport q ∪ tsupport (∇ q)) := hs.union (gradient_compact hs)
  obtain ⟨R, hR, hsub⟩ := hs'.isBounded.subset_closedBall_lt 0 (0 : R3)
  let T := ‖y‖ + R
  have hT : 0 < T := by positivity
  have hout (r : ℝ) (ω : U) (hr : T < |r|) : y + r • (ω : R3) ∉ tsupport q ∪ tsupport (∇ q) := by
    intro hm
    have hball := hsub hm
    have hR' : ‖y + r • (ω : R3)‖ ≤ R := by simpa [Metric.mem_closedBall] using hball
    have htri := norm_sub_le (y + r • (ω : R3)) y
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_sphere ω, mul_one] at htri
    dsimp [T] at hr
    linarith
  have hds : HasCompactSupport d := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_univ :
      IsCompact (Icc (-T) T ×ˢ (univ : Set U)))
    intro p hp
    by_contra h
    apply hp
    have hnot : p.1 ∉ Icc (-T) T := fun hm => h ⟨hm, trivial⟩
    have hr : T < |p.1| := by
      apply lt_of_not_ge
      intro habs
      exact hnot (abs_le.mp habs)
    dsimp [d]
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hout p.1 p.2 hr (Or.inr hm)), inner_zero_left]
  have hi : Integrable d (((volume : Measure ℝ).restrict (Ioi 0)).prod unitSphereMeasure) :=
    hd.integrable_of_hasCompactSupport hds
  have hFTC (ω : U) : (∫ r in Ioi (0 : ℝ), d (r, ω)) = -q y := by
    have hderiv (r : ℝ) : HasDerivAt (fun s : ℝ => q (y + s • (ω : R3))) (d (r, ω)) r := by
      have hray : HasDerivAt (fun s : ℝ => y + s • (ω : R3)) (ω : R3) r :=
        (((hasDerivAt_id r).smul_const (ω : R3)).const_add y).congr_deriv (one_smul _ _)
      have hq' := hq.differentiable one_ne_zero (y + r • (ω : R3))
      have hcomp := hq'.hasFDerivAt.comp_hasDerivAt r hray
      simpa only [Function.comp_def, d, inner_gradient_left] using hcomp
    have hdi : IntegrableOn (fun r : ℝ => d (r, ω)) (Ioi (0 : ℝ)) volume := by
      apply Continuous.integrable_of_hasCompactSupport
        (hd.comp (show Continuous (fun r : ℝ => (r, ω)) by fun_prop))
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
      intro r hr
      by_contra hm
      have hr' : T < |r| := lt_of_not_ge fun ha => hm (abs_le.mp ha)
      exact hr (show d (r, ω) = 0 by
        dsimp [d]
        rw [image_eq_zero_of_notMem_tsupport (fun hv => hout r ω hr' (Or.inr hv)), inner_zero_left])
    have hlim : Tendsto (fun r : ℝ => q (y + r • (ω : R3))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ((eventually_gt_atTop T).mono fun r hr => ?_)
      exact (image_eq_zero_of_notMem_tsupport
        (fun hm => hout r ω (hr.trans_le (le_abs_self _)) (Or.inl hm))).symm
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun r _ => hderiv r) hdi hlim
  change (∫ r in Ioi (0 : ℝ), ∫ ω : U, d (r, ω) ∂unitSphereMeasure) = -q y
  rw [← integral_prod d hi, integral_prod_symm d hi]
  simp_rw [hFTC]
  simp

/-- Radial flux against a compact test potential, with the Coulomb normalization. -/
lemma integral_inner_gradient_coulombField {q : R3 → ℝ} (hq : ContDiff ℝ 1 q)
    (hs : HasCompactSupport q) (y : R3) :
    (∫ z : R3, inner ℝ (∇ q z) (z - y) / ‖z - y‖ ^ 3) = -(4 * Real.pi) * q y := by
  let J : R3 → ℝ := fun z => inner ℝ (∇ q z) (z - y) / ‖z - y‖ ^ 3
  have hi : Integrable J volume := integrable_inner_gradient_coulombField hq hs y
  change (∫ z : R3, J z) = _
  rw [← integral_add_left_eq_self (μ := (volume : Measure R3)) J y,
    integral_polar_R3 (hi.comp_add_left y)]
  have hpolar :
      (∫ r in Ioi (0 : ℝ), r ^ 2 *
        ∫ ω : Metric.sphere (0 : R3) 1, J (y + r • (ω : R3)) ∂unitSphereMeasure) =
      ∫ r in Ioi (0 : ℝ),
        ∫ ω : Metric.sphere (0 : R3) 1,
          inner ℝ (∇ q (y + r • (ω : R3))) (ω : R3) ∂unitSphereMeasure := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr0 : 0 < r := hr
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    dsimp only [J]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le, norm_sphere ω,
      mul_one, real_inner_smul_right]
    field_simp [hr0.ne']
  rw [hpolar, integral_ray_gradient hq hs y]
  ring

private def softRadius (ε : ℝ) (y z : R3) : ℝ := Real.sqrt (‖z - y‖ ^ 2 + ε ^ 2)

private def regKernel (ε : ℝ) (y z : R3) : ℝ := (softRadius ε y z)⁻¹

private lemma softRadius_pos {ε : ℝ} (hε : 0 < ε) (y z : R3) :
    0 < softRadius ε y z :=
  Real.sqrt_pos.mpr (by positivity)

private lemma norm_le_softRadius (ε : ℝ) (y z : R3) : ‖z - y‖ ≤ softRadius ε y z := by
  calc
    ‖z - y‖ = Real.sqrt (‖z - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ softRadius ε y z := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

private lemma regKernel_contDiff {ε : ℝ} (hε : 0 < ε) (y : R3) :
    ContDiff ℝ 1 (regKernel ε y) := by
  have h : ContDiff ℝ 1 (fun z : R3 => ‖z - y‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact ((h.add contDiff_const).sqrt (fun z => by positivity)).inv
    (fun z => (softRadius_pos hε y z).ne')

private lemma regKernel_gradient {ε : ℝ} (hε : 0 < ε) (y z : R3) :
    ∇ (regKernel ε y) z = -(softRadius ε y z ^ 3)⁻¹ • (z - y) := by
  have hshift := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const y
  have hbase := hshift.norm_sq.add_const (ε ^ 2)
  have hpos : 0 < ‖z - y‖ ^ 2 + ε ^ 2 := by positivity
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hbase
  change HasFDerivAt (softRadius ε y) _ z at hsqrt
  have hs := softRadius_pos hε y z
  have hi := (hasDerivAt_inv hs.ne').comp_hasFDerivAt z hsqrt
  change HasFDerivAt (regKernel ε y) _ z at hi
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hi.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro d
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  simp only [smul_apply, comp_apply, id_apply, innerSL_apply_apply]
  rw [two_smul]
  simp only [id_eq, smul_eq_mul]
  change -(softRadius ε y z ^ 2)⁻¹ *
    (1 / (2 * softRadius ε y z) * (inner ℝ (z - y) d + inner ℝ (z - y) d)) =
      -(softRadius ε y z ^ 3)⁻¹ * inner ℝ (z - y) d
  rw [← two_mul (inner ℝ (z - y) d)]
  field_simp [hs.ne']

private lemma integral_regularized_green {q : R3 → ℝ} (hq : ContDiff ℝ 2 q)
    (hs : HasCompactSupport q) {ε : ℝ} (hε : 0 < ε) (y : R3) :
    (∫ z : R3, regKernel ε y z * testLaplacian q z) =
      ∫ z : R3, inner ℝ (∇ q z) (z - y) / softRadius ε y z ^ 3 := by
  rw [integral_mul_testLaplacian hq hs (regKernel_contDiff hε y), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [regKernel_gradient hε, real_inner_smul_right]
  ring

private lemma integral_green {q : R3 → ℝ} (hq : ContDiff ℝ 2 q)
    (hs : HasCompactSupport q) (y : R3) :
    (∫ z : R3, testLaplacian q z * ‖y - z‖⁻¹) = -(4 * Real.pi) * q y := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεp (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let W : R3 → ℝ := testLaplacian q
  let I : R3 → ℝ := fun z => inner ℝ (∇ q z) (z - y)
  have hW : Continuous W := testLaplacian_continuous hq
  have hWs : HasCompactSupport W := testLaplacian_compact hs
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hgrad := gradient_continuous hq1
  have hgradS := gradient_compact hs
  have hI : Continuous I := by dsimp [I]; fun_prop
  have hne : ∀ᵐ z : R3 ∂volume, z ≠ y :=
    compl_mem_ae_iff.mpr (measure_singleton y)
  have hrad (z : R3) : Tendsto (fun n => softRadius (ε n) y z) atTop (𝓝 ‖z - y‖) := by
    have hcont : Continuous (fun e : ℝ => softRadius e y z) := by dsimp [softRadius]; fun_prop
    have hr := hcont.continuousAt.tendsto.comp hε
    simpa [Function.comp_def, softRadius, Real.sqrt_sq (norm_nonneg (z - y))] using hr
  have hleft : Tendsto (fun n => ∫ z : R3, regKernel (ε n) y z * W z) atTop
      (𝓝 (∫ z : R3, W z * ‖y - z‖⁻¹)) := by
    refine tendsto_integral_of_dominated_convergence (fun z : R3 => ‖W z‖ * ‖y - z‖⁻¹)
      (fun n => ((regKernel_contDiff (hεp n) y).continuous.mul hW).aestronglyMeasurable)
      (integrable_inv_norm_mul_of_admissibleBg
        (admissibleBg_of_continuous_compact hW.norm (hWs.comp_left norm_zero) (fun _ => norm_nonneg _)) y)
      (fun n => ?_) ?_
    · filter_upwards [hne] with z hz
      rw [norm_mul, regKernel, Real.norm_of_nonneg (inv_nonneg.mpr (softRadius_pos (hεp n) y z).le),
        norm_sub_rev y z, mul_comm ‖W z‖]
      exact mul_le_mul_of_nonneg_right
        (inv_le_inv₀ (softRadius_pos (hεp n) y z)
          (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) |>.2 (norm_le_softRadius _ _ _)) (norm_nonneg _)
    · filter_upwards [hne] with z hz
      have hn : ‖z - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
      have hv := ((hrad z).inv₀ hn).mul (tendsto_const_nhds (x := W z))
      simpa [regKernel, norm_sub_rev y z, mul_comm] using hv
  have hright : Tendsto (fun n => ∫ z : R3, I z / softRadius (ε n) y z ^ 3) atTop
      (𝓝 (∫ z : R3, I z / ‖z - y‖ ^ 3)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z : R3 => ‖∇ q z‖ * (‖z - y‖ ^ 2)⁻¹) ?_
      (integrable_compact_mul_inv_sq hgrad.norm (hgradS.comp_left norm_zero) y)
      (fun n => ?_) ?_
    · intro n
      have hradc : Continuous (softRadius (ε n) y) := by unfold softRadius; fun_prop
      exact (hI.div (hradc.pow 3) (fun z => pow_ne_zero _ (softRadius_pos (hεp n) y z).ne')).aestronglyMeasurable
    · filter_upwards [hne] with z hz
      have hpos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      have hb : ‖z - y‖ ^ 3 ≤ softRadius (ε n) y z ^ 3 :=
        pow_le_pow_left₀ hpos.le (norm_le_softRadius _ _ _) 3
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (softRadius_pos (hεp n) y z).le 3)]
      calc
        _ ≤ |I z| / ‖z - y‖ ^ 3 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hb
        _ ≤ ‖∇ q z‖ * ‖z - y‖ / ‖z - y‖ ^ 3 :=
          div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)
        _ = _ := by field_simp [hpos.ne']
    · filter_upwards [hne] with z hz
      exact (tendsto_const_nhds (x := I z)).div ((hrad z).pow 3)
        (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)))
  have he (n : ℕ) : (∫ z : R3, regKernel (ε n) y z * W z) =
      ∫ z : R3, I z / softRadius (ε n) y z ^ 3 :=
    integral_regularized_green hq hs (hεp n) y
  simp_rw [he] at hleft
  exact (tendsto_nhds_unique hleft hright).trans (integral_inner_gradient_coulombField hq1 hs y)

/-- Charge producing a compact test potential in the physical Coulomb normalization. -/
def poissonTrial (q : R3 → ℝ) (z : R3) : ℝ := -(4 * Real.pi)⁻¹ * testLaplacian q z

lemma poissonTrial_coulombIntegrable {q : R3 → ℝ} (hq : ContDiff ℝ 2 q) (hs : HasCompactSupport q) :
    CoulombIntegrable (poissonTrial q) :=
  coulombIntegrable_of_continuous_compact (continuous_const.mul (testLaplacian_continuous hq))
    (HasCompactSupport.mul_left (testLaplacian_compact hs))

theorem coulombPot_poissonTrial {q : R3 → ℝ} (hq : ContDiff ℝ 2 q) (hs : HasCompactSupport q)
    (y : R3) : coulombPot (poissonTrial q) y = q y := by
  unfold coulombPot poissonTrial
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_green hq hs y]
  have hp : (4 * Real.pi) ≠ 0 := by positivity
  field_simp [hp]

theorem directCoulomb_poissonTrial {q : R3 → ℝ} (hq : ContDiff ℝ 2 q) (hs : HasCompactSupport q) :
    DirectCoulomb (poissonTrial q) =
      1 / (8 * Real.pi) * ∫ z : R3, ‖∇ q z‖ ^ 2 := by
  have ha := poissonTrial_coulombIntegrable hq hs
  calc
    DirectCoulomb (poissonTrial q) = (1 / 2 : ℝ) *
        ∫ z : R3, poissonTrial q z * coulombPot (poissonTrial q) z := by
      rw [DirectCoulomb_eq_bilinear ha, ← two_mul_DirectCoulombBilinear_eq_integral_mul_coulombPot ha ha]
      ring
    _ = (1 / 2 : ℝ) * (-(4 * Real.pi)⁻¹ * (∫ z : R3, q z * testLaplacian q z)) := by
      simp_rw [coulombPot_poissonTrial hq hs, poissonTrial, mul_assoc,
        mul_comm (testLaplacian q _) (q _)]
      rw [integral_const_mul]
    _ = _ := by
      rw [integral_mul_testLaplacian hq hs (hq.of_le (by norm_num))]
      simp_rw [real_inner_self_eq_norm_sq]
      field_simp [Real.pi_ne_zero]
      ring

lemma gradient_mul_of_differentiableAt {u w : R3 → ℝ} {y : R3}
    (hu : DifferentiableAt ℝ u y) (hw : DifferentiableAt ℝ w y) :
    ∇ (fun z => u z * w z) y = u y • ∇ w y + w y • ∇ u y := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hu.hasFDerivAt.mul hw.hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_add_left, real_inner_smul_left, inner_gradient_left]

def cutoffRadius (n : ℕ) : ℝ := (n : ℝ) + 1

lemma cutoffRadius_ge_one (n : ℕ) : 1 ≤ cutoffRadius n :=
  le_add_of_nonneg_left (Nat.cast_nonneg n)

lemma one_lt_cutoffRadius_eventually (r : ℝ) : ∀ᶠ n in (atTop : Filter ℕ), r < cutoffRadius n := by
  obtain ⟨N, hN⟩ := exists_nat_gt r
  refine eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ?_⟩
  exact (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))

end

end LiebOxford.Blueprint.OneSided.S
