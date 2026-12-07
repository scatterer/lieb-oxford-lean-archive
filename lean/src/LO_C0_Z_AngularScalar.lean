import LO_C0_Z_Setup
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Filter
open scoped Topology
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Z

noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => raw.space
local notation "du" => volume.restrict (Ioo (0 : ℝ) 1)

theorem law_primitive_bound {f : ℝ → ℝ} (hf : Integrable f volume)
    (hdom : ∀ u, f u ∈ Icc 0 (bulkLaw u)) {u : ℝ} (hu : 0 ≤ u) :
    primF f u ∈ Icc 0 (min 1 ((3/2)*u^(1/3 : ℝ))) := by
  have hle : primF f u ≤ primF bulkLaw u :=
    intervalIntegral.integral_mono_on hu hf.intervalIntegrable S.bulkLaw_integrable.intervalIntegrable
      fun s _ => (hdom s).2
  exact ⟨intervalIntegral.integral_nonneg_of_forall hu (fun s => (hdom s).1),
    hle.trans (l13Law.2.2.2.2.2.2.2.1 u hu).2⟩

theorem bulk_B_and_H_integrable {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (h9 : L9Statement) (h10 : L10Statement) :
    Integrable (fun u => bulkLaw u ^ 2 * raw.H h u) du ∧
    Integrable (fun u => bulkLaw u ^ 2 * raw.B h u) du := by
  obtain ⟨_, hcont, hB⟩ := h9 hh
  obtain ⟨hHm, hH, _⟩ := h10 hh
  have hbm : AEMeasurable (raw.B h) du :=
    (hcont.continuousOn.mono Ioo_subset_Ioi_self).aemeasurable measurableSet_Ioo
  have hBi : Integrable (fun u => bulkLaw u ^ 2 * raw.B h u) du := by
    refine (eulerWeight_integrates.1.const_mul (raw.power h)).mono'
      ((S.bulkLaw_measurable.pow_const 2).aemeasurable.mul hbm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hb := (hB u hu.1).2.2.2.1
    have hI : 0 ≤ raw.power h := by
      have hb1 := (hB 1 zero_lt_one).2.2.2.1
      simpa only [Real.one_rpow, mul_one] using hb1.1.le.trans hb1.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hb.1.le)]
    calc
      _ ≤ bulkLaw u ^ 2 * (raw.power h*u^(2/3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hb.2 (sq_nonneg _)
      _ ≤ _ := by
        unfold eulerWeight
        nlinarith [mul_nonneg (mul_nonneg hI (S.bulkLaw_nonneg u))
          (Real.rpow_nonneg hu.1.le (2/3 : ℝ))]
  refine ⟨hBi.mono' ((S.bulkLaw_measurable.pow_const 2).mul hHm).aestronglyMeasurable ?_, hBi⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hH u hu.1.le).1)]
  exact mul_le_mul_of_nonneg_left (hH u hu.1.le).2 (sq_nonneg _)

private theorem zero_off {f : ℝ → ℝ} (hdom : ∀ u, f u ∈ Icc 0 (bulkLaw u))
    {u : ℝ} (hu : u ∉ Ioo 0 1) : f u = 0 :=
  le_antisymm ((hdom u).2.trans_eq (show bulkLaw u = 0 from ite_eq_right hu)) (hdom u).1

private theorem integral_supported {g : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hg : ∀ t ∉ s, g t = 0) :
    (∫ t in s, g t) = ∫ t, g t := by
  rw [← integral_indicator hs]
  exact integral_congr_ae (ae_of_all _ fun t => by
    by_cases ht : t ∈ s
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht, hg t ht])

private theorem integrable_supported {g : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hg : ∀ t ∉ s, g t = 0) (hi : IntegrableOn g s) :
    Integrable g volume := by
  refine (hi.integrable_indicator hs).congr (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ s
  · exact indicator_of_mem ht _
  · rw [indicator_of_notMem ht, hg t ht]

private theorem F_sq_boundary {f : ℝ → ℝ} {B : ℝ → ℝ} {I t : ℝ} (ht : 0 < t)
    (hI : 0 ≤ I) (hB : deriv B t ∈ Icc 0 (I*t^(-(1/3) : ℝ)))
    (hF : primF f t ∈ Icc 0 (min 1 ((3/2)*t^(1/3 : ℝ)))) :
    deriv B t * primF f t ^ 2 ∈ Icc 0 ((9/4)*I*t^(1/3 : ℝ)) := by
  refine ⟨mul_nonneg hB.1 (sq_nonneg _), ?_⟩
  calc
    _ ≤ (I*t^(-(1/3):ℝ))*((3/2)*t^(1/3:ℝ))^2 := by
      exact mul_le_mul hB.2 (pow_le_pow_left₀ hF.1 (hF.2.trans (min_le_right _ _)) 2)
        (sq_nonneg _) (mul_nonneg hI (Real.rpow_nonneg ht.le _))
    _ = _ := by
      have hr : t^(-(1/3):ℝ)*t^(1/3:ℝ) = 1 := by rw [← Real.rpow_add ht]; norm_num
      linear_combination ((9/4)*I*t^(1/3:ℝ))*hr

/-- The first two angular terms cancel across the full charge interval. -/
theorem angular_charge {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (hden : DensityIntegrabilityStatement) (h3 : L3Statement) (h4 : L4Statement) (h7 : L7Statement)
    (h9 : L9Statement) (h10 : L10Statement) {f : ℝ → ℝ}
    (hf : Integrable f volume) (hfm : Measurable f)
    (hdom : ∀ u, f u ∈ Icc 0 (bulkLaw u))
    (hFd : ∀ u, 0 < u → HasDerivAt (primF f) (f u) u) :
    let m := raw.mass h
    let μ := (volume.restrict (Ioo 0 m)).prod ν
    let a := fun p : ℝ × R3 => primF f p.1^2 * raw.q h p.1 p.2^4
    let b := fun p : ℝ × R3 => primF f p.1 * f p.1 * raw.q h p.1 p.2 * raw.S h p.1 p.2
    let d := fun p : ℝ × R3 => f p.1^2 * raw.hKernel h p.1 p.2
    AngularIntegrable h f ∧ Integrable (fun u => f u^2 * raw.H h u) du ∧
    (∫ p, a p - 6*b p + 9*d p ∂μ) = 9 * ∫ u, f u^2 * raw.H h u ∂du := by
  dsimp only
  have : SFinite ν := by unfold Units.space; infer_instance
  let m := raw.mass h
  let I := raw.power h
  let B := raw.B h
  let μ₀ := volume.restrict (Ioo 0 m)
  let μ := μ₀.prod ν
  let F := primF f
  let a := fun p : ℝ × R3 => F p.1^2 * raw.q h p.1 p.2^4
  let b := fun p : ℝ × R3 => F p.1 * f p.1 * raw.q h p.1 p.2 * raw.S h p.1 p.2
  let d := fun p : ℝ × R3 => f p.1^2 * raw.hKernel h p.1 p.2
  let a₀ := fun u : ℝ => F u^2 * (-d2 B u)
  let b₀ := fun u : ℝ => F u * f u * deriv B u
  have hm : 0 < m := (hden hh).2.2.1
  have hI : 0 ≤ I := (hden hh).2.2.2.1.le
  have hFcont : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0
  have hF (u : ℝ) (hu : 0 ≤ u) := law_primitive_bound hf hdom hu
  obtain ⟨_, _, _, _, _, _, _, _, _, hconst, _, _, h7d⟩ := h7 hh
  obtain ⟨_, hBc, hB⟩ := h9 hh
  obtain ⟨hHm, hH, h10i⟩ := h10 hh
  have hBm : deriv B m = 0 := by
    have hM : HasDerivAt B (deriv B m) m :=
      ((hBc.differentiableOn (by norm_num) m hm).differentiableAt (Ioi_mem_nhds hm)).hasDerivAt
    have ht : HasDerivWithinAt B (0:ℝ) (Ici m) m :=
      (hasDerivAt_const m (B m)).hasDerivWithinAt.congr
        (fun u hu => (hconst u hu).2.2) rfl
    exact ((hM.hasDerivWithinAt (s := Ici m)).derivWithin (uniqueDiffWithinAt_Ici m)).symm.trans
      (ht.derivWithin (uniqueDiffWithinAt_Ici m))
  have hB1c : ContDiffOn ℝ 1 (deriv B) (Ioi 0) :=
    hBc.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hB2c : ContinuousOn (d2 B) (Ioi 0) :=
    hB1c.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hB1 {u : ℝ} (hu : 0 < u) := (hB u hu).2.2.2.2.1
  have hB2 {u : ℝ} (hu : 0 < u) : d2 B u ≤ 0 := (hB u hu).2.2.2.2.2
  have hb₀i : Integrable b₀ μ₀ := by
    have hbmeas : AEMeasurable (deriv B) μ₀ :=
      (hB1c.continuousOn.mono Ioo_subset_Ioi_self).aemeasurable measurableSet_Ioo
    refine (hf.integrableOn.const_mul ((3/2)*I)).mono'
      ((hFcont.measurable.mul hfm).aemeasurable.mul hbmeas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hup : F u*deriv B u ≤ (3/2)*I := by
      have h₁ := (hF u hu.1.le).2.trans (min_le_right _ _)
      have h₂ := hB1 hu.1
      have hx := mul_le_mul h₁ h₂.2 h₂.1 (mul_nonneg (by norm_num) (Real.rpow_nonneg hu.1.le _))
      have hr : u^(1/3:ℝ)*u^(-(1/3):ℝ) = 1 := by rw [← Real.rpow_add hu.1]; norm_num
      exact hx.trans_eq (by linear_combination ((3/2)*I)*hr)
    change ‖F u*f u*deriv B u‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hF u hu.1.le).1 (hdom u).1) (hB1 hu.1).1),
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right hup (hdom u).1
  have hb₀n {u : ℝ} (hu : 0 < u) : 0 ≤ b₀ u :=
    mul_nonneg (mul_nonneg (hF u hu.le).1 (hdom u).1) (hB1 hu).1
  have ha₀n {u : ℝ} (hu : 0 < u) : 0 ≤ a₀ u :=
    mul_nonneg (sq_nonneg _) (neg_nonneg.mpr (hB2 hu))
  have hc (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun u => deriv B u*F u^2) (-a₀ u+2*b₀ u) u := by
    have hd := ((hB1c.differentiableOn (by norm_num) u hu).differentiableAt (Ioi_mem_nhds hu)).hasDerivAt
    convert hd.mul ((hFd u hu).pow 2) using 1
    dsimp [a₀,b₀,d2]
    ring
  have hpart {s : ℝ} (hs : 0 < s) (hsm : s ≤ m) :
      IntegrableOn a₀ (Ioc s m) ∧
      (∫ u in Ioc s m, a₀ u) = deriv B s * F s^2 + 2*∫ u in Ioc s m, b₀ u := by
    have hac : ContinuousOn a₀ (Icc s m) :=
      (hFcont.pow 2).continuousOn.mul (hB2c.neg.mono fun _ (hu : _ ∈ Icc s m) => hs.trans_le hu.1)
    have hai : IntegrableOn a₀ (Ioc s m) volume := hac.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hbi : IntegrableOn b₀ (Ioo s m) volume := (show IntegrableOn b₀ (Ioo 0 m) volume from hb₀i).mono_set
      (show Ioo s m ⊆ Ioo 0 m from fun _ hu => ⟨hs.trans hu.1, hu.2⟩)
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at hbi
    have haiNeg : IntegrableOn (fun u => -a₀ u) (Ioc s m) volume :=
      hai.neg.congr_fun (fun _ _ => rfl) measurableSet_Ioc
    have hi : IntegrableOn (fun u => -a₀ u + 2 * b₀ u) (Ioc s m) volume :=
      haiNeg.add (hbi.const_mul (2 : ℝ))
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := m)
      (fun t ht => by rw [uIcc_of_le hsm] at ht; exact hc t (hs.trans_le ht.1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsm).mpr hi)
    rw [intervalIntegral.integral_of_le hsm, integral_add haiNeg (hbi.const_mul (2 : ℝ)),
      integral_neg, integral_const_mul, hBm, zero_mul, zero_sub] at he
    exact ⟨hai, by linarith only [he]⟩
  let δ := fun n : ℕ => m * (((n:ℝ)+1)⁻¹)
  have hδ0 (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδm (n : ℕ) : δ n ≤ m :=
    mul_le_of_le_one_right hm.le ((inv_le_one₀ (by positivity : 0 < (n:ℝ)+1)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [δ, Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp hn).const_mul m
  have hbnd (n : ℕ) := F_sq_boundary (hδ0 n) hI (hB1 (hδ0 n)) (hF _ (hδ0 n).le)
  have hb₀Ioc : IntegrableOn b₀ (Ioc 0 m) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hb₀i
  have hai : IntegrableOn a₀ (Ioc 0 m) := by
    let U := (9/4)*I*m^(1/3:ℝ) + 2*∫ t in Ioc 0 m, b₀ t
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := U)
      (fun n => (hpart (hδ0 n) (hδm n)).1) hδ
    exact Eventually.of_forall fun n => by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht =>
        Real.norm_of_nonneg (ha₀n ((hδ0 n).trans ht.1))), (hpart (hδ0 n) (hδm n)).2]
      have hr := Real.rpow_le_rpow (hδ0 n).le (hδm n) (by norm_num : (0:ℝ) ≤ 1/3)
      have hsub : Ioc (δ n) m ⊆ Ioc 0 m := fun _ ht => ⟨(hδ0 n).trans ht.1, ht.2⟩
      have hbsmall : (∫ t in Ioc (δ n) m, b₀ t) ≤ ∫ t in Ioc 0 m, b₀ t := by
        rw [← Measure.restrict_restrict_of_subset hsub]
        apply setIntegral_le_integral hb₀Ioc
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hb₀n ht.1
      dsimp [U]
      linarith only [(hbnd n).2, mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (9/4)*I), hbsmall]
  have htend (g : ℝ → ℝ) (hgi : IntegrableOn g (Ioc 0 m)) :
      Tendsto (fun n => ∫ u in Ioc (δ n) m, g u) atTop (𝓝 (∫ u in Ioc 0 m, g u)) := by
    let G := (Ioc 0 m).indicator g
    have hG : Integrable G volume := hgi.integrable_indicator measurableSet_Ioc
    have hC : Continuous (fun b : ℝ => -(∫ x in m..b, G x)) :=
      (intervalIntegral.continuous_primitive (fun _ _ => hG.intervalIntegrable) m).neg
    have h := hC.continuousAt.tendsto.comp hδ
    have he {s : ℝ} (hs : 0 ≤ s) (hsm : s ≤ m) :
        -(∫ u in m..s, G u) = ∫ u in Ioc s m, g u := by
      rw [← intervalIntegral.integral_symm, intervalIntegral.integral_of_le hsm]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        indicator_of_mem (show t ∈ Ioc (0:ℝ) m from ⟨hs.trans_lt ht.1, ht.2⟩) _
    have h' := h.congr' (Eventually.of_forall fun n => he (hδ0 n).le (hδm n))
    rwa [he le_rfl hm.le] at h'
  have hboundary : Tendsto (fun n => deriv B (δ n) * F (δ n)^2) atTop (𝓝 0) := by
    have hU := ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).continuousAt.tendsto.comp
      hδ).const_mul ((9/4)*I)
    have hU' : Tendsto (fun n => (9/4)*I*(δ n)^(1/3 : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0), mul_zero] using hU
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU'
      (fun n => (hbnd n).1) (fun n => (hbnd n).2)
  have hcancel : (∫ u, a₀ u ∂μ₀) = 2*∫ u, b₀ u ∂μ₀ := by
    have hl := htend a₀ hai
    have hr := hboundary.add ((htend b₀ hb₀Ioc).const_mul (2:ℝ))
    have hr' : Tendsto (fun n => ∫ u in Ioc (δ n) m, a₀ u) atTop
        (𝓝 (2*∫ u in Ioc 0 m, b₀ u)) := by
      simpa only [zero_add] using hr.congr' (Eventually.of_forall fun n =>
        (hpart (hδ0 n) (hδm n)).2.symm)
    simpa only [μ₀, integral_Ioc_eq_integral_Ioo] using tendsto_nhds_unique hl hr'
  have ha₀i : Integrable a₀ μ₀ := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo] at hai
  have hqm := (h4 hh).2.2.2.2.2.2.1
  have hSm := (h4 hh).2.2.2.2.2.2.2.1
  have haM : Measurable a := ((hFcont.measurable.pow_const 2).comp measurable_fst).mul (hqm.pow_const 4)
  have hbM : Measurable b := ((((hFcont.measurable.mul hfm).comp measurable_fst).mul hqm).mul hSm)
  have haSlice {u : ℝ} (hu : u ∈ Ioo 0 m) :
      Integrates ν (fun y => a (u,y)) ((9/2)*a₀ u) := by
    have hq := (h7d u hu.1).2.2.2.2.1
    have hbd := ((h7d u hu.1).2.2.2.2.2.2.2.1).deriv
    refine ⟨hq.const_mul (F u^2), ?_⟩
    change (∫ y, F u^2*raw.q h u y^4 ∂ν) = _
    rw [integral_const_mul]; dsimp only [a₀, d2]; rw [hbd]
    ring
  have hqS_nonneg {u : ℝ} (hu : u ∈ Ioo 0 m) (y : R3) :
      0 ≤ raw.q h u y * raw.S h u y := by
    rw [Units.q, ite_eq_left hu]
    exact mul_nonneg (inv_nonneg.mpr ((h4 hh).2.2.1 u hu y).2.2.2.1.le)
      ((h4 hh).2.2.2.2.2.2.2.2.1 u y).1
  have hbSlice {u : ℝ} (hu : u ∈ Ioo 0 m) :
      Integrates ν (fun y => b (u,y)) ((3/2)*b₀ u) := by
    have hh1 := h7d u hu.1
    have hident := (hB u hu.1).2.2.1
    have hbd := hh1.2.2.2.2.2.2.1.deriv
    have he : (fun y => b (u,y)) = fun y => (F u*f u)*(raw.q h u y*raw.S h u y) := by
      funext y
      dsimp [b]
      ring
    rw [he]
    refine ⟨hh1.2.2.1.const_mul _, ?_⟩
    rw [integral_const_mul]; dsimp only [b₀]; rw [hbd]
    linear_combination -((F u*f u)/3)*hident
  have haInt : Integrable a μ := by
    refine (integrable_prod_iff haM.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (haSlice hu).1
    · refine (ha₀i.const_mul (9/2)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      change (9/2)*a₀ u = ∫ y, ‖a (u,y)‖ ∂ν
      rw [show (fun y => ‖a (u,y)‖) = fun y => a (u,y) from
        funext fun y => Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
      exact (haSlice hu).2.symm
  have hbInt : Integrable b μ := by
    refine (integrable_prod_iff hbM.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (hbSlice hu).1
    · refine (hb₀i.const_mul (3/2)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      change (3/2)*b₀ u = ∫ y, ‖b (u,y)‖ ∂ν
      have he : ∀ y, 0 ≤ b (u,y) := fun y => by
        dsimp [b]
        rw [mul_assoc (F u*f u)]
        exact mul_nonneg (mul_nonneg (hF u hu.1.le).1 (hdom u).1) (hqS_nonneg hu y)
      simp_rw [Real.norm_of_nonneg (he _)]
      exact (hbSlice hu).2.symm
  have hddu : Integrable (fun u => f u^2*raw.H h u) du := by
    refine (bulk_B_and_H_integrable hh h9 h10).1.mono'
      ((hfm.pow_const 2).mul hHm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hH u hu.1.le).1)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hdom u).1 (hdom u).2 2) (hH u hu.1.le).1
  have hd₁ {u : ℝ} (hu : u ∉ Ioo (0:ℝ) 1) : f u^2*raw.H h u = 0 := by
    rw [zero_off hdom hu]
    simp
  have hd₂ {u : ℝ} (hu : u ∉ Ioo 0 m) : f u^2*raw.H h u = 0 := by
    rw [Units.H, ite_eq_right (show u ∉ Ioo 0 (raw.mass h) from hu), mul_zero]
  have hdμ : Integrable (fun u => f u^2*raw.H h u) μ₀ :=
    (integrable_supported measurableSet_Ioo (fun _ => hd₁) hddu).integrableOn
  have hdm : AEMeasurable d μ := by
    let r := fun p : ℝ × R3 => (raw.q h p.1 p.2)⁻¹
    let sm := fun p : ℝ × R3 => sphereMean h p.2 (r p)
    let d' := fun p : ℝ × R3 => f p.1^2 * (r p^2 * sm p * raw.S h p.1 p.2)
    have hr : Measurable r := hqm.inv
    have hs : Measurable sm := by
      have h0 := (h3 hh).1.continuous.measurable.comp (measurable_snd.prodMk hr)
      rwa [Function.comp_def] at h0
    have hd' : Measurable d' := ((hfm.pow_const 2).comp measurable_fst).mul
      (((hr.pow_const 2).mul hs).mul hSm)
    refine hd'.aemeasurable.congr ?_
    have hmem : ∀ᵐ p : ℝ × R3 ∂μ, p ∈ Ioo 0 m ×ˢ (univ : Set R3) := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact ae_of_all _ fun _ => ⟨hu, mem_univ _⟩
    filter_upwards [hmem] with p hp
    have hu : p.1 ∈ Ioo 0 m := hp.1
    dsimp [d', d, sm, r, Units.hKernel]
    rw [Units.q, ite_eq_left hu, inv_inv, Units.S, ite_eq_right (ne_of_gt hu.1), ite_eq_left hu]
    ring
  have hdNonneg {u : ℝ} (hu : u ∈ Ioo 0 m) (y : R3) :
      0 ≤ raw.hKernel h u y := by
    unfold Units.hKernel
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ((h4 hh).2.2.1 u hu y).2.2.2.2.2.2.2.2.2.2.1.le
  have hdSlice {u : ℝ} (hu : u ∈ Ioo 0 m) :
      Integrates ν (fun y => d (u,y)) (f u^2*raw.H h u) := by
    refine ⟨(h10i u hu).const_mul (f u^2), ?_⟩
    simp only [d, integral_const_mul, Units.H,
      ite_eq_left (show u ∈ Ioo 0 (raw.mass h) from hu), Units.fieldFactor, div_one]
  have hdInt : Integrable d μ := by
    refine (integrable_prod_iff hdm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (hdSlice hu).1
    · refine hdμ.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      change f u^2*raw.H h u = ∫ y, ‖d (u,y)‖ ∂ν
      have he : ∀ y, 0 ≤ d (u,y) := fun y => mul_nonneg (sq_nonneg (f u)) (hdNonneg hu y)
      simp_rw [Real.norm_of_nonneg (he _)]
      exact (hdSlice hu).2.symm
  have haVal : (∫ p, a p ∂μ) = (9/2)*∫ u, a₀ u ∂μ₀ := by
    rw [integral_prod _ haInt, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (haSlice hu).2
  have hbVal : (∫ p, b p ∂μ) = (3/2)*∫ u, b₀ u ∂μ₀ := by
    rw [integral_prod _ hbInt, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (hbSlice hu).2
  have hdVal : (∫ p, d p ∂μ) = ∫ u, f u^2*raw.H h u ∂du := by
    rw [integral_prod _ hdInt, integral_supported measurableSet_Ioo (fun _ => hd₁)]
    calc
      _ = ∫ u, f u^2*raw.H h u ∂μ₀ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact (hdSlice hu).2
      _ = _ := integral_supported measurableSet_Ioo (fun _ => hd₂)
  refine ⟨⟨haInt, hbInt, hdInt⟩, hddu, ?_⟩
  have hab : Integrable (fun p => a p - 6*b p) μ := haInt.sub (hbInt.const_mul 6)
  change (∫ p, a p - 6*b p + 9*d p ∂μ) = _
  rw [integral_add hab (hdInt.const_mul 9),
    integral_sub haInt (hbInt.const_mul 6), integral_const_mul, integral_const_mul, haVal, hbVal, hdVal, hcancel]
  ring

end

end LiebOxford.Blueprint.C0.Z
