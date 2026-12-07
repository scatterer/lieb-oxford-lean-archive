import LO_C0_Z_AngularScalar
import LO_C0_Z_Pool
import LO1486_A_Calculus
import LO_C0_X_Ball
import LO_C0_X_Stopping

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ENNReal Gradient
open LiebOxford.Blueprint.OneSided
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.BlueprintVerify.StoppingRadiusReduction (ballMass_measurable_prod)

namespace LiebOxford.Blueprint.C0.Z

noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space
local notation "du" => volume.restrict (Ioo (0 : ℝ) 1)
local notation "Sphere" => Metric.sphere (0 : R3) 1

private def angularPull (h : R3 → ℝ) (f : ℝ → ℝ) (p : R3 × ℝ) : ℝ :=
  let (y,t) := p
  let α := sphereMean h y t
  let β := sphereMoment h y t
  let F := primF f (raw.M h y t)
  let g := f (raw.M h y t)
  F^2/t^4 - 6*F*g*(α^2-‖β‖^2)/(α*t) + 9*g^2*t^2*(α^2-‖β‖^2)

private theorem sphere_mean_pos {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (h3 : L3Statement) (y : R3) {t : ℝ} (ht : 0 < t) : 0 < sphereMean h y t := by
  obtain ⟨_, _, hp, _, hlt, _⟩ := (h3 hh).2.2.2.2.2.1 y t ht
  have hmul : 0 < 3*t^2*sphereMean h y t := hp ▸ (norm_nonneg _).trans_lt hlt
  exact pos_of_mul_pos_right hmul (by positivity)

private theorem sphere_square {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (h3 : L3Statement) {f : ℝ → ℝ} (hg : SiteGradient h f) (y : R3) {t : ℝ} (ht : 0 < t) :
    let g := fun ω : Sphere => siteSquare h f (y+t • (ω:R3),y)
    Integrates unitSphereMeasure g (angularPull h f (y,t) * sphereMean h y t) := by
  dsimp only
  let M := raw.M h y t
  let α := sphereMean h y t
  let β := sphereMoment h y t
  let F := primF f M
  let g := f M
  let a := 3*t*g
  let b := F/t^2-a*α
  let ρ := fun ω : Sphere => h (y+t • (ω:R3))
  have hpoint (ω : Sphere) :
      siteSquare h f (y+t • (ω:R3),y) =
      ρ ω * ((a^2*‖β‖^2+b^2)+2*a*b*inner ℝ β (ω:R3)) := by
    let x := y+t • (ω:R3)
    have hnorm : ‖x-y‖ = t := by
      dsimp [x]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, norm_eq_of_mem_sphere ω, mul_one]
    have hxy : x ≠ y := by
      intro he
      rw [he, sub_self, norm_zero] at hnorm
      exact ht.ne hnorm
    have hω : ‖x-y‖⁻¹ • (x-y) = (ω:R3) := by
      rw [hnorm, show x-y=t • (ω:R3) by dsimp [x]; abel, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have hd := (hg x y hxy).gradient
    rw [hω, hnorm] at hd
    have he : ∇ (sitePot (raw.dxDensity h) f x) y = a • β + b • (ω:R3) := by
      rw [hd]
      simp only [a, b, α, β, F, g, M, smul_sub, sub_smul, smul_smul]
      abel
    change h x*‖∇ (sitePot (raw.dxDensity h) f x) y‖^2 = _
    rw [he, norm_add_sq_real, norm_smul, norm_smul, norm_eq_of_mem_sphere ω, mul_one, mul_pow,
      Real.norm_eq_abs a, Real.norm_eq_abs b, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hρc : Continuous ρ := by
    have := hh.smooth.continuous
    dsimp only [ρ]
    fun_prop
  have hρ := OneSided.A.sphere_integrable hρc
  have hρinner : Integrable (fun ω => ρ ω*inner ℝ β (ω:R3)) unitSphereMeasure :=
    OneSided.A.sphere_integrable (by fun_prop)
  have hinner : (∫ ω, ρ ω*inner ℝ β (ω:R3) ∂unitSphereMeasure) = ‖β‖^2 := by
    have he : (fun ω : Sphere => ρ ω*inner ℝ β (ω:R3)) =
        fun ω => innerSL ℝ β (ρ ω • (ω:R3)) := by
      funext ω
      rw [innerSL_apply_apply, real_inner_smul_right]
    rw [he, ContinuousLinearMap.integral_comp_comm _ (OneSided.A.sphere_integrable
      (by fun_prop : Continuous fun ω : Sphere => ρ ω • (ω : R3))), innerSL_apply_apply]
    exact real_inner_self_eq_norm_sq β
  have he : (fun ω : Sphere => siteSquare h f (y+t • (ω:R3),y)) =
      fun ω => (a^2*‖β‖^2+b^2)*ρ ω + (2*a*b)*(ρ ω*inner ℝ β (ω:R3)) := by
    funext ω
    rw [hpoint]
    ring
  refine ⟨?_, ?_⟩
  · rw [he]
    exact (hρ.const_mul _).add (hρinner.const_mul _)
  · rw [he, integral_add (hρ.const_mul _) (hρinner.const_mul _), integral_const_mul, integral_const_mul,
      hinner]
    change (a^2*‖β‖^2+b^2)*α + (2*a*b)*‖β‖^2 = _
    have hα : 0 < α := sphere_mean_pos hh h3 y ht
    dsimp [angularPull, a, b, F, g, M]
    change _ = (F^2/t^4 - 6*F*g*(α^2-‖β‖^2)/(α*t) + 9*g^2*t^2*(α^2-‖β‖^2))*α
    field_simp [ht.ne', hα.ne']
    ring

theorem raw_diagonal_null : (Measure.prod ν ν) {p : R3 × R3 | p.1 = p.2} = 0 := by
  have : SFinite ν := by unfold Units.space; infer_instance
  have hm : MeasurableSet {p : R3 × R3 | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.prod_apply hm]
  have he : ∀ x : R3, Prod.mk x ⁻¹' {p : R3 × R3 | p.1 = p.2} = {x} := by
    intro x
    ext y
    exact eq_comm
  simp [he, Units.space, smul_apply]

private theorem angular_at_root {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (h3 : L3Statement) (h4 : L4Statement) (f : ℝ → ℝ)
    {u : ℝ} (hu : u ∈ Ioo 0 (raw.mass h)) (y : R3) :
    angularPull h f (y,raw.r h u y) =
      primF f u^2 * raw.q h u y^4 -
      6*(primF f u * f u * raw.q h u y * raw.S h u y) +
      9*(f u^2*raw.hKernel h u y) := by
  let t := raw.r h u y
  let b := sphereMean h y t
  let a := sphereMoment h y t
  obtain ⟨_, _, _, ht, hm, hp, _, hgrad, _⟩ := (h4 hh).2.2.1 u hu y
  obtain ⟨_, _, hP, hV, _⟩ := (h3 hh).2.2.2.2.2.1 y t ht
  have hb : 0 < b := sphere_mean_pos hh h3 y ht
  have hσ : raw.sigma h u y = 1-‖a‖^2/b^2 := by
    unfold Units.sigma
    rw [hgrad.gradient, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hp.le)),
      neg_neg, hP, hV, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 3*t^2)]
    change 1-((3*t^2*b)⁻¹*((3*t^2)*‖a‖))^2 = _
    have ht' : t ≠ 0 := ht.ne'
    have hb' : b ≠ 0 := hb.ne'
    have hfrac : (3*t^2*b)⁻¹*((3*t^2)*‖a‖) = ‖a‖ / b := by
      field_simp [ht', hb']
    rw [hfrac, div_pow]
  change primF f (raw.M h y t)^2/t^4 -
    6*primF f (raw.M h y t)*f (raw.M h y t)*(b^2-‖a‖^2)/(b*t) +
    9*f (raw.M h y t)^2*t^2*(b^2-‖a‖^2) = _
  rw [hm, Units.q, ite_eq_left hu, Units.S, ite_eq_right (ne_of_gt hu.1), ite_eq_left hu, Units.hKernel, hσ]
  change _ = primF f u^2*(t⁻¹)^4 -
    6*(primF f u*f u*t⁻¹*(b*(1-‖a‖^2/b^2))) +
    9*(f u^2*(t^2*b^2*(1-‖a‖^2/b^2)))
  field_simp [ht.ne', hb.ne']

/-- Angular integration of the site square, including the bulk law at interior masses. -/
private theorem angular_energy {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (hden : DensityIntegrabilityStatement) (h3 : L3Statement) (h4 : L4Statement)
    (h4sub : L4SubstitutionStatement) (h7 : L7Statement) (h9 : L9Statement) (h10 : L10Statement)
    {f : ℝ → ℝ} (hf : Integrable f volume) (hfm : Measurable f)
    (hdom : ∀ u, f u ∈ Icc 0 (bulkLaw u))
    (hFd : ∀ u, 0 < u → HasDerivAt (primF f) (f u) u) :
    AngularIntegrable h f ∧ Integrable (siteSquare h f) (Measure.prod ν ν) ∧
      Integrable (fun u => f u^2 * raw.H h u) du ∧
      (1/6)*(∫ p, siteSquare h f p ∂(Measure.prod ν ν)) = (3/2)*∫ u, f u^2*raw.H h u ∂du := by
  have : SFinite ν := by unfold Units.space; infer_instance
  let m := raw.mass h
  let μu := volume.restrict (Ioo 0 m)
  let θ := angularPull h f
  let F := primF f
  let a := fun p : ℝ × R3 => F p.1^2 * raw.q h p.1 p.2^4
  let b := fun p : ℝ × R3 => F p.1*f p.1*raw.q h p.1 p.2*raw.S h p.1 p.2
  let d := fun p : ℝ × R3 => f p.1^2*raw.hKernel h p.1 p.2
  let pull := fun p : ℝ × R3 => a p-6*b p+9*d p
  obtain ⟨hang, hHi, hval⟩ := angular_charge hh hden h3 h4 h7 h9 h10 hf hfm hdom hFd
  have hpull : Integrable pull (μu.prod ν) :=
    (hang.1.sub (hang.2.1.const_mul 6)).add (hang.2.2.const_mul 9)
  have hFcont : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0
  have hM := ballMass_measurable_prod (g := raw.dxDensity h) (hh.smooth.continuous.measurable.const_mul (c ^ 3))
  have hα := (h3 hh).1.continuous.measurable
  have hβ := (h3 hh).2.1.continuous.measurable
  have hθ : Measurable θ := by
    have hFt : Measurable (fun p : R3 × ℝ => F (raw.M h p.1 p.2)) := hFcont.measurable.comp hM
    have hft : Measurable (fun p : R3 × ℝ => f (raw.M h p.1 p.2)) := hfm.comp hM
    have hdiff : Measurable (fun p : R3 × ℝ => sphereMean h p.1 p.2 ^ 2 - ‖sphereMoment h p.1 p.2‖ ^ 2) :=
      (hα.pow_const 2).sub (hβ.norm.pow_const 2)
    exact (((hFt.pow_const 2).div (measurable_snd.pow_const 4)).sub
      ((((hFt.const_mul 6).mul hft).mul hdiff).div (hα.mul measurable_snd))).add
      ((((hft.pow_const 2).const_mul 9).mul (measurable_snd.pow_const 2)).mul hdiff)
  let ρ := fun p : R3 × ℝ => θ p*raw.P h p.1 p.2
  have hsub := (h4sub hh).2 θ
    (hθ.indicator (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioi))
  have hiρ : Integrable ρ raw.cylinder := hsub.2.1.mpr <| hpull.congr (by
    have hm : ∀ᵐ p : ℝ × R3 ∂(μu.prod ν), p.1 ∈ Ioo 0 m := by
      exact (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).mpr
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ae_of_all _ fun _ => hu)
    filter_upwards [hm] with p hp
    exact (angular_at_root hh h3 h4 f hp p.2).symm)
  have hρval : (∫ p, ρ p ∂raw.cylinder) = 9*∫ u, f u^2*raw.H h u ∂du := by
    rw [(hsub.2.2 hiρ).1, ← hval]
    apply integral_congr_ae
    have hm : ∀ᵐ p : ℝ × R3 ∂(μu.prod ν), p.1 ∈ Ioo 0 m := by
      exact (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).mpr
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ae_of_all _ fun _ => hu)
    filter_upwards [hm] with p hp
    exact angular_at_root hh h3 h4 f hp p.2
  let normd := fun p : R3 × R3 => ‖p.1-p.2‖
  let ω := fun p : R3 × R3 => (normd p)⁻¹ • (p.1-p.2)
  let v := fun p => (F (raw.M h p.2 (normd p))/(normd p)^2) • ω p +
    (3*normd p*f (raw.M h p.2 (normd p))) •
      (sphereMoment h p.2 (normd p)-sphereMean h p.2 (normd p) • ω p)
  let J := fun p : R3 × R3 => h p.1*‖v p‖^2
  have hn : Measurable normd := (measurable_fst.sub measurable_snd).norm
  have hω : Measurable ω := hn.inv.smul (measurable_fst.sub measurable_snd)
  have ha := measurable_snd.prodMk hn
  have hMy : Measurable (fun p : R3 × R3 => raw.M h p.2 (normd p)) := by
    have h0 := hM.comp ha
    rwa [Function.comp_def] at h0
  have hfty : Measurable (fun p : R3 × R3 => f (raw.M h p.2 (normd p))) := by
    have h0 := hfm.comp hMy
    rwa [Function.comp_def] at h0
  have hFy : Measurable (fun p : R3 × R3 => F (raw.M h p.2 (normd p))) := by
    have h0 := hFcont.measurable.comp hMy
    rwa [Function.comp_def] at h0
  have hαy : Measurable (fun p : R3 × R3 => sphereMean h p.2 (normd p)) := by
    have h0 := hα.comp ha
    rwa [Function.comp_def] at h0
  have hβy : Measurable (fun p : R3 × R3 => sphereMoment h p.2 (normd p)) := by
    have h0 := hβ.comp ha
    rwa [Function.comp_def] at h0
  have hJ : Measurable J := (hh.smooth.continuous.measurable.comp measurable_fst).mul
    ((((hFy.div (hn.pow_const 2)).smul hω).add
      (((hn.const_mul 3).mul hfty).smul (hβy.sub (hαy.smul hω)))).norm.pow_const 2)
  have hJ0 (p : R3 × R3) : 0 ≤ J p := mul_nonneg (hh.pos _).le (sq_nonneg _)
  have hg := site_gradient h3 h4 hh hFd
  have hJ_eq (p : R3 × R3) (hp : p.1 ≠ p.2) : J p = siteSquare h f p := by
    have heq := (hg _ _ hp).gradient
    unfold siteSquare
    rw [heq]
  have hJae : J =ᵐ[Measure.prod ν ν] siteSquare h f := by
    have hne : ∀ᵐ p : R3 × R3 ∂(Measure.prod ν ν), p.1 ≠ p.2 := by
      rw [ae_iff]
      simpa only [not_not] using raw_diagonal_null
    exact hne.mono hJ_eq
  have hpol (y : R3) :
      (∫⁻ x, ENNReal.ofReal (J (x,y)) ∂ν) =
        ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (ρ (y,t)) := by
    have hJy : Measurable (fun x : R3 => ENNReal.ofReal (J (x,y))) :=
      (hJ.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    rw [raw_polar_lintegral hJy y]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have he (ω : Sphere) : J (y+t • (ω:R3),y) = siteSquare h f (y+t • (ω:R3),y) := by
      apply hJ_eq
      have hn : ‖y+t • (ω:R3)-y‖ = t := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_of_mem_sphere ω, mul_one]
      intro heq
      dsimp only at heq
      rw [heq, sub_self, norm_zero] at hn
      exact ht0.ne hn
    obtain ⟨hi, hv⟩ := sphere_square hh h3 hg y ht0
    have hnon (ω : Sphere) : 0 ≤ siteSquare h f (y+t • (ω:R3),y) :=
      mul_nonneg (hh.pos _).le (sq_nonneg _)
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnon),
      ← ENNReal.ofReal_mul (by positivity), hv]
    dsimp [ρ]
    rw [((h3 hh).2.2.2.2.2.1 y t ht0).2.2.1]
    congr 1
    ring
  have hρNonneg : 0 ≤ᵐ[raw.cylinder] ρ := by
    have ht : ∀ᵐ p : R3 × ℝ ∂raw.cylinder, p.2 ∈ Ioi (0:ℝ) := by
      exact (Measure.ae_prod_iff_ae_ae (measurable_snd (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))))).mpr
        (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ht] with p hp
    have hp0 : 0 < p.2 := hp
    have hρ : ρ p = 3*p.2^2*(θ p*sphereMean h p.1 p.2) := by
      dsimp [ρ]
      rw [((h3 hh).2.2.2.2.2.1 p.1 p.2 hp0).2.2.1]
      ring
    rw [hρ, ← (sphere_square hh h3 hg p.1 hp0).2]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => mul_nonneg (hh.pos _).le (sq_nonneg _))
  have hlin : (∫⁻ p, ENNReal.ofReal (J p) ∂(Measure.prod ν ν)) = ENNReal.ofReal (∫ p, ρ p ∂raw.cylinder) := by
    rw [lintegral_prod_symm' _ hJ.ennreal_ofReal, ofReal_integral_eq_lintegral_ofReal hiρ hρNonneg]
    rw [Units.cylinder, lintegral_prod _ hiρ.aemeasurable.ennreal_ofReal]
    exact lintegral_congr hpol
  have hJi : Integrable J (Measure.prod ν ν) := by
    refine ⟨hJ.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.eNorm_eq_ofReal (hJ0 _)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hJi' := hJi.congr hJae
  have heq : (∫ p, siteSquare h f p ∂(Measure.prod ν ν)) = ∫ p, ρ p ∂raw.cylinder := by
    rw [← ofReal_integral_eq_lintegral_ofReal hJi (ae_of_all _ hJ0)] at hlin
    have hr : 0 ≤ ∫ p, ρ p ∂raw.cylinder := integral_nonneg_of_ae hρNonneg
    have hreal := congrArg ENNReal.toReal hlin
    rw [ENNReal.toReal_ofReal (integral_nonneg hJ0), ENNReal.toReal_ofReal hr] at hreal
    rw [← integral_congr_ae hJae]
    exact hreal
  refine ⟨hang, hJi', hHi, ?_⟩
  rw [heq, hρval]
  ring

theorem l14_of (h7 : L7Statement) (h9 : L9Statement) (h10 : L10Statement) : L14Statement := by
  intro h C A hh
  obtain ⟨hH, hB⟩ := bulk_B_and_H_integrable hh h9 h10
  refine ⟨hH, hB, ?_, ?_⟩
  · intro j
    let L := S.bulkCutoffLaw j
    have hfi := (l13Law.2.2.2.2.2.2.2.2.1 j).1
    have hdom (u : ℝ) : L.f u ∈ Icc 0 (bulkLaw u) := ⟨L.nonneg u, S.bulkCutoffLaw_le_bulkLaw j u⟩
    obtain ⟨ha, hi, hHi, he⟩ := angular_energy hh X.densityIntegrability X.l3 X.l4 X.l4Substitution h7 h9 h10
      hfi L.smooth.continuous.measurable hdom (fun u _ => S.primF_hasDerivAt L.smooth.continuous u)
    refine ⟨ha, hi, hHi, he, mul_le_mul_of_nonneg_left (integral_mono_ae hHi hH ?_) (by norm_num)⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hdom u).1 (hdom u).2 2) ((h10 hh).2.1 u hu.1.le).1
  · refine mul_le_mul_of_nonneg_left (integral_mono_ae hH hB ?_) (by norm_num)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_le_mul_of_nonneg_left ((h10 hh).2.1 u hu.1.le).2 (sq_nonneg _)

theorem l14Bulk_of (h7 : L7Statement) (h9 : L9Statement) (h10 : L10Statement) : L14BulkStatement := by
  intro h C A hh
  dsimp only
  obtain ⟨ha, hi, hHi, hv⟩ := angular_energy hh X.densityIntegrability X.l3 X.l4 X.l4Substitution h7 h9 h10
    S.bulkLaw_integrable S.bulkLaw_measurable (fun u => ⟨S.bulkLaw_nonneg u, le_rfl⟩)
    (fun _ => primF_bulk_hasDerivAt)
  have hcut := (l14_of h7 h9 h10 hh).2.2.1
  let E := fun j : ℕ => (3/2 : ℝ)*∫ u, (S.bulkCutoffLaw j).f u^2*raw.H h u ∂du
  have heq (j : ℕ) : (1/6 : ℝ)*(∫ p, siteSquare h (S.bulkCutoffLaw j).f p ∂(Measure.prod ν ν)) = E j :=
    (hcut j).2.2.2.1
  refine ⟨raw_diagonal_null, ha, hi, fun j => (hcut j).2.1, hHi, hv, ?_, ?_⟩
  · intro i j hij
    dsimp only
    rw [heq, heq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply integral_mono_ae (hcut i).2.2.1 (hcut j).2.2.1
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ((S.bulkCutoffLaw i).nonneg u)
      (S.bulkCutoffLaw_monotone u hij) 2) ((h10 hh).2.1 u hu.1.le).1
  · simp_rw [heq]
    rw [hv]
    apply Tendsto.const_mul
    apply tendsto_integral_of_dominated_convergence (fun u => bulkLaw u^2*raw.H h u)
      (fun j => (hcut j).2.2.1.aestronglyMeasurable) hHi
    · intro j
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hH := ((h10 hh).2.1 u hu.1.le).1
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hH)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ((S.bulkCutoffLaw j).nonneg u)
        (S.bulkCutoffLaw_le_bulkLaw j u) 2) hH
    · exact ae_of_all _ fun u => ((S.bulkCutoffLaw_tendsto u).pow 2).mul_const _

end

end LiebOxford.Blueprint.C0.Z
