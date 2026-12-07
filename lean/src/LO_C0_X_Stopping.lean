import LO_C0_X_Ball
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Consolidated module `LO_C0_X_Stopping`

Combines: `LO_C0_X_Profile`, `LO_C0_X_Inverse`, `LO_C0_X_Tail`, `LO_C0_X_Stopping`, `LO_C0_X_Substitution`, `LO_C0_X_Charge`.
-/

section LO_C0_X_Profile_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.BlueprintVerify.StoppingRadiusReduction
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

theorem mass_profile {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) (y : R3) :
    StrictMonoOn (raw.M h y) (Ioi 0) ∧ BijOn (raw.M h y) (Ioi 0) (Ioo 0 (raw.mass h)) := by
  have hi : Integrable (raw.dxDensity h) volume := (density_integrable_volume hh).const_mul _
  have hc := ballMass_continuous hi y
  have hzero : raw.M h y 0 = 0 := by simp [Units.M, ballMass]
  have hmono : StrictMonoOn (raw.M h y) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    intro t ht
    rw [interior_Ici] at ht
    change 0 < deriv (raw.M h y) t
    rw [(raw_M_deriv hh.smooth.continuous y ht).deriv]
    exact raw_P_pos hh y ht
  have hle (t : ℝ) : raw.M h y t ≤ raw.mass h := by
    rw [raw_mass_eq]
    exact ballMass_le_integral (fun z => mul_nonneg (pow_nonneg c_pos.le 3) (hh.pos z).le) hi y t
  have mono' := hmono.mono (Ioi_subset_Ici_self (a := (0 : ℝ)))
  refine ⟨mono', ?_, mono'.injOn, ?_⟩
  · intro t ht
    change 0 < t at ht
    refine ⟨hzero.symm.trans_lt (hmono self_mem_Ici ht.le ht), ?_⟩
    exact (hmono ht.le (show 0 ≤ t + 1 by linarith) (by linarith : t < t+1)).trans_le (hle _)
  · intro u hu
    have hlim : Tendsto (fun n : ℕ => raw.M h y n) atTop (𝓝 (raw.mass h)) := by
      have hm : Monotone (fun n : ℕ => ball y (n : ℝ)) := fun _ _ hij => ball_subset_ball (by exact_mod_cast hij)
      have h := tendsto_setIntegral_of_monotone (μ := volume) (f := raw.dxDensity h)
        (fun _ : ℕ => measurableSet_ball) hm hi.integrableOn
      simpa only [iUnion_ball_nat, setIntegral_univ, raw_mass_eq, Units.M, ballMass] using h
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hu.2)).exists
    obtain ⟨t, ht, he⟩ := intermediate_value_Ioo (a := 0) (b := (n : ℝ))
      (Nat.cast_nonneg n) hc.continuousOn (show u ∈ Ioo (raw.M h y 0) (raw.M h y n) from
        ⟨hzero.trans_lt hu.1, hn⟩)
    exact ⟨t, ht.1, he⟩

theorem radius_eq_root {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    {u : ℝ} (hu : u ∈ Ioo 0 (raw.mass h)) {y : R3} {t : ℝ} (ht : 0 < t) (he : raw.M h y t = u) :
    raw.r h u y = t := by
  have hset : {s : ℝ | 0 < s ∧ raw.M h y s = u} = {t} := by
    ext s
    exact ⟨fun hs => (mass_profile hh y).1.injOn hs.1 ht (hs.2.trans he.symm),
      fun hs => by rw [mem_singleton_iff.mp hs]; exact ⟨ht, he⟩⟩
  simp [Units.r, hu, hset]

theorem radius_root {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) {u : ℝ}
    (hu : u ∈ Ioo 0 (raw.mass h)) (y : R3) : 0 < raw.r h u y ∧ raw.M h y (raw.r h u y) = u := by
  obtain ⟨t, ht, he⟩ := (mass_profile hh y).2.surjOn hu
  rw [radius_eq_root hh hu ht he]
  exact ⟨ht, he⟩

theorem radius_mass {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) (y : R3) {t : ℝ}
    (ht : 0 < t) : raw.r h (raw.M h y t) y = t :=
  radius_eq_root hh ((mass_profile hh y).2.mapsTo ht) ht rfl

theorem radius_limits {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) (y : R3) :
    Tendsto (raw.r h · y) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (raw.r h · y) (𝓝[<] (raw.mass h)) atTop := by
  obtain ⟨hs, hb⟩ := mass_profile hh y
  have hm := (densityIntegrability hh).2.2.1
  constructor
  · apply tendsto_order.mpr
    refine ⟨fun a ha => ?_, fun b hbpos => ?_⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hm)] with u hu hu'
      exact ha.trans (radius_root hh ⟨hu, hu'⟩ y).1
    · have hb' := hb.mapsTo hbpos
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hb'.1)] with u hu hu'
      have hroot := radius_root hh ⟨hu, lt_trans hu' hb'.2⟩ y
      exact (hs.lt_iff_lt hroot.1 hbpos).mp (hroot.2.trans_lt hu')
  · apply Filter.tendsto_atTop.mpr
    intro b
    let t := max 1 b
    have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
    have hmt := hb.mapsTo ht
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hmt.2)] with u hu hu'
    have hroot := radius_root hh ⟨lt_trans hmt.1 hu', hu⟩ y
    exact (le_max_right 1 b).trans ((hs.lt_iff_lt ht hroot.1).mp (hu'.trans_eq hroot.2.symm)).le

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Profile_sec

section LO_C0_X_Inverse_sec

open MeasureTheory Set Filter
open scoped Topology Gradient
open LiebOxford.Blueprint.OneSided
open ContinuousLinearMap (inl inr fst snd)
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

theorem radius_regular {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) {u : ℝ}
    (hu : u ∈ Ioo 0 (raw.mass h)) (y : R3) :
    ContDiffAt ℝ 4 (fun p : ℝ × R3 => raw.r h p.1 p.2) (u,y) ∧
    HasDerivAt (fun s => raw.r h s y) (raw.P h y (raw.r h u y))⁻¹ u ∧
    HasGradientAt (raw.r h u) (-(raw.P h y (raw.r h u y))⁻¹ • raw.V h y (raw.r h u y)) y := by
  let p := (u,y)
  let t := raw.r h u y
  let P := raw.P h y t
  let V := raw.V h y t
  have ht := radius_root hh hu y
  have hP : 0 < P := raw_P_pos hh y ht.1
  let F (w : (ℝ × R3) × ℝ) := raw.M h w.1.2 w.2 - w.1.1
  have hM := OneSided.A.ballMass_smooth_pos (n := 4) (h := raw.dxDensity h) (contDiff_const.mul hh.smooth)
  have hMa := hM.contDiffAt (OneSided.A.isOpen_positiveCylinder.mem_nhds
    (show (y,t) ∈ OneSided.A.positiveCylinder from ht.1))
  have hF : ContDiffAt ℝ 4 F (p,t) :=
    (hMa.comp (p,t) ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk contDiffAt_snd)).sub
      (contDiffAt_fst.comp _ contDiffAt_fst)
  have dF := (hF.differentiableAt (by norm_num)).hasFDerivAt
  let B := (innerSL ℝ V).comp (snd ℝ ℝ R3) - fst ℝ ℝ R3
  have hB : fderiv ℝ F (p,t) ∘L inl ℝ (ℝ × R3) ℝ = B := by
    apply (dF.comp p (hasFDerivAt_prodMk_left p t)).unique
    change HasFDerivAt (fun w : ℝ × R3 => raw.M h w.2 t - w.1)
      (((innerSL ℝ V).comp (snd ℝ ℝ R3)) - fst ℝ ℝ R3) p
    exact (((raw_M_grad (hh.smooth.of_le (by norm_num)) y ht.1).hasFDerivAt.comp p
      (hasFDerivAt_snd (p := p) (𝕜 := ℝ))).sub (hasFDerivAt_fst (p := p) (𝕜 := ℝ)))
  let E := ContinuousLinearEquiv.unitsEquivAut ℝ (_root_.Units.mk0 P hP.ne')
  have hE : fderiv ℝ F (p,t) ∘L inr ℝ (ℝ × R3) ℝ = E.toContinuousLinearMap := by
    apply (dF.comp t (hasFDerivAt_prodMk_right p t)).unique
    exact ((raw_M_deriv hh.smooth.continuous y ht.1).sub_const u).hasFDerivAt
  have hi : (fderiv ℝ F (p,t) ∘L inr ℝ (ℝ × R3) ℝ).IsInvertible := ⟨E, hE.symm⟩
  have hn : (4 : WithTop ℕ∞) ≠ 0 := by norm_num
  let R := hF.implicitFunction hn hi
  have hR := hF.contDiffAt_implicitFunction hn hi
  have hval : R p = t := hF.implicitFunction_apply_self hn hi
  have hpos : ∀ᶠ w in 𝓝 p, 0 < R w :=
    hR.continuousAt (lt_mem_nhds (hval.trans_gt ht.1))
  have hmem : ∀ᶠ w in 𝓝 p, w.1 ∈ Ioo 0 (raw.mass h) :=
    continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hu)
  have he : (fun w : ℝ × R3 => raw.r h w.1 w.2) =ᶠ[𝓝 p] R := by
    filter_upwards [hpos, hmem, hF.eventually_apply_implicitFunction hn hi] with w hw hm hwF
    apply radius_eq_root hh hm hw
    change raw.M h w.2 (R w) - w.1 = raw.M h y t - u at hwF
    linarith [ht.2]
  have hd := (hF.hasStrictFDerivAt_implicitFunction hn hi).hasFDerivAt.congr_of_eventuallyEq he
  rw [hB, hE, ContinuousLinearMap.inverse_equiv] at hd
  refine ⟨hR.congr_of_eventuallyEq he, ?_, ?_⟩
  · apply (hd.comp u (hasFDerivAt_prodMk_left u y)).hasDerivAt.congr_deriv
    simp [B, E, ContinuousLinearEquiv.unitsEquivAut_apply_symm, P, t]
  · apply (hd.comp y (hasFDerivAt_prodMk_right u y)).congr_fderiv
    ext v
    simp [B, E, ContinuousLinearEquiv.unitsEquivAut_apply_symm, P, V, t, mul_comm]

theorem measurable_radius {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) :
    Measurable (fun p : ℝ × R3 => raw.r h p.1 p.2) := by
  classical
  let s := {p : ℝ × R3 | p.1 ∈ Ioo 0 (raw.mass h)}
  have hs : MeasurableSet s := measurable_fst measurableSet_Ioo
  have hc : ContinuousOn (fun p : ℝ × R3 => raw.r h p.1 p.2) s :=
    fun p hp => (radius_regular hh hp p.2).1.continuousAt.continuousWithinAt
  convert hc.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hs using 1
  funext p
  by_cases hp : p ∈ s
  · simp only [piecewise, ite_eq_left hp]
  · simp only [piecewise, ite_eq_right hp]
    exact ite_eq_right hp

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Inverse_sec

section LO_C0_X_Tail_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.BlueprintVerify.StoppingRadiusReduction
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

theorem tail_mass {h : R3 → ℝ} {C A R : ℝ} (hh : PositiveDensity h C A) (hR : 0 < R) :
    (∫ z in (closedBall (0 : R3) R)ᶜ, raw.dxDensity h z) ≤ 3*A/(5*R^5) := by
  let g := (closedBall (0 : R3) R)ᶜ.indicator (raw.dxDensity h)
  have hgm : MeasurableSet (closedBall (0 : R3) R)ᶜ := measurableSet_closedBall.compl
  have hi : Integrable (raw.dxDensity h) volume := (density_integrable_volume hh).const_mul _
  have hgp (z : R3) : 0 ≤ g z := indicator_nonneg (fun x _ =>
    mul_nonneg (pow_nonneg c_pos.le 3) (hh.pos x).le) _
  let F (s : ℝ) := c^3*A*s^(-(6 : ℝ))
  have hF : IntegrableOn F (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(6 : ℝ) < -1) hR).const_mul _
  have hhdec (z : R3) : h z ≤ A/(1+‖z‖)^8 :=
    (Real.le_norm_self _).trans (by simpa only [norm_iteratedFDeriv_zero] using hh.decay_bound 0 (by decide) z)
  have hrule (s : ℝ) (hs : 0 < s) :
      s^2 * (∫ ω : OneSided.A.Sphere, g (s • (ω : R3)) ∂unitSphereMeasure) ≤ (Ioi R).indicator F s := by
    have he (ω : OneSided.A.Sphere) : ‖s • (ω : R3)‖ = s := by simp [norm_smul, Real.norm_of_nonneg hs.le]
    by_cases hrs : R < s
    · rw [indicator_of_mem (show s ∈ Ioi R from hrs)]
      have hb (ω : OneSided.A.Sphere) : g (s • (ω : R3)) ≤ c^3*(A/s^8) := by
        have hn : s • (ω : R3) ∈ (closedBall (0 : R3) R)ᶜ := by simp [he, hrs.not_ge]
        rw [show g (s • (ω : R3)) = c^3*h (s • (ω : R3)) from indicator_of_mem hn _]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg c_pos.le 3)
        apply (hhdec _).trans
        rw [he]
        exact div_le_div_of_nonneg_left hh.decay_pos.le (by positivity)
          (pow_le_pow_left₀ hs.le (by linarith) _)
      calc
        _ ≤ s^2 * ∫ _ : OneSided.A.Sphere, c^3*(A/s^8) ∂unitSphereMeasure := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact integral_mono_of_nonneg (.of_forall fun ω => hgp _) (integrable_const _) (.of_forall hb)
        _ = _ := by simp [F]; field_simp
    · rw [indicator_of_notMem (show s ∉ Ioi R from hrs)]
      have hz (ω : OneSided.A.Sphere) : g (s • (ω : R3)) = 0 := by
        apply indicator_of_notMem
        simp [he, le_of_not_gt hrs]
      simp [hz]
  rw [← integral_indicator hgm, integral_polar_R3 (hi.indicator hgm)]
  change 4*Real.pi*(∫ s in Ioi 0, s^2*(∫ ω : OneSided.A.Sphere, g (s • (ω : R3)) ∂unitSphereMeasure)) ≤ _
  calc
    _ ≤ 4*Real.pi*∫ s in Ioi (0 : ℝ), (Ioi R).indicator F s := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply integral_mono_of_nonneg (.of_forall fun s => mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => hgp _))
        (hF.integrable_indicator measurableSet_Ioi).integrableOn
      exact (ae_restrict_mem measurableSet_Ioi).mono hrule
    _ = _ := by
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hR.le)]
      simp only [F, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(6 : ℝ) < -1) hR]
      norm_num [c_cubed, Real.rpow_neg hR.le, Real.rpow_ofNat]
      field_simp

theorem radius_far_lower {h : R3 → ℝ} {C A R u : ℝ} (hh : PositiveDensity h C A)
    (hu : u ∈ Ioo 0 (raw.mass h)) (hR : 0 < R) (htail : 3*A/(5*R^5) < u) (y : R3) :
    ‖y‖ - R ≤ raw.r h u y := by
  by_contra! hshort
  have hsub : ball y (raw.r h u y) ⊆ (closedBall 0 R)ᶜ := by
    intro z hz hzin
    have hx := dist_triangle y z 0
    rw [dist_zero_right, dist_zero_right, dist_comm y z] at hx
    have hz' := mem_ball.mp hz
    have hzin' : ‖z‖ ≤ R := by simpa using hzin
    linarith
  have hi : Integrable (raw.dxDensity h) volume := (density_integrable_volume hh).const_mul _
  have he := setIntegral_mono_set (f := raw.dxDensity h) hi.integrableOn
    (.of_forall fun z => mul_nonneg (pow_nonneg c_pos.le 3) (hh.pos z).le) (Eventually.of_forall hsub)
  exact (not_le.mpr htail) ((radius_root hh hu y).2.symm.le.trans (he.trans (tail_mass hh hR)))

theorem radius_far_upper {h : R3 → ℝ} {C A R u : ℝ} (hh : PositiveDensity h C A)
    (hu : u ∈ Ioo 0 (raw.mass h)) (hR : 0 < R) (htail : 3*A/(5*R^5) < raw.mass h-u) (y : R3) :
    raw.r h u y ≤ ‖y‖ + R := by
  by_contra! hlong
  have hsub : closedBall (0 : R3) R ⊆ ball y (raw.r h u y) :=
    closedBall_subset_ball' (by simpa [add_comm] using hlong)
  have hi : Integrable (raw.dxDensity h) volume := (density_integrable_volume hh).const_mul _
  have he := setIntegral_mono_set (f := raw.dxDensity h) hi.integrableOn
    (.of_forall fun z => mul_nonneg (pow_nonneg c_pos.le 3) (hh.pos z).le) (.of_forall hsub)
  have hc := integral_add_compl (s := closedBall (0 : R3) R) measurableSet_closedBall hi
  rw [← raw_mass_eq] at hc
  have hr := (radius_root hh hu y).2
  change (∫ z in closedBall (0:R3) R, raw.dxDensity h z) ≤ raw.M h y (raw.r h u y) at he
  linarith [tail_mass hh hR]

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Tail_sec

section LO_C0_X_Stopping_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

theorem radius_cap {h : R3 → ℝ} {C A u : ℝ} (hh : PositiveDensity h C A)
    (hu : u ∈ Ioo 0 (raw.mass h)) (y : R3) : (u/C)^(1/3 : ℝ) ≤ raw.r h u y := by
  obtain ⟨ht, he⟩ := radius_root hh hu y
  have hcap := raw_M_cap_on hh.smooth.continuous y ht.le (D := C) (fun z _ => hh.bounded z)
  rw [he] at hcap
  rw [one_div, Real.rpow_inv_le_iff_of_pos (div_nonneg hu.1.le hh.cap_pos.le) ht.le (by norm_num),
    Real.rpow_ofNat, div_le_iff₀ hh.cap_pos]
  linarith

theorem radius_grad_lt {h : R3 → ℝ} {C A u : ℝ} (hh : PositiveDensity h C A)
    (hu : u ∈ Ioo 0 (raw.mass h)) (y : R3) : ‖∇ (raw.r h u) y‖ < 1 := by
  have ht := (radius_root hh hu y).1
  have hp := raw_P_pos hh y ht
  rw [(radius_regular hh hu y).2.2.gradient, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    ← div_eq_inv_mul, div_lt_one hp]
  exact raw_V_lt_P hh y ht

private theorem q_eq_inv (h : R3 → ℝ) (u : ℝ) (y : R3) :
    raw.q h u y = (raw.r h u y)⁻¹ := by
  by_cases hu : u ∈ Ioo 0 (raw.mass h) <;> simp [Units.q, Units.r, hu]

private theorem q_gradient_bound {h : R3 → ℝ} {C A u : ℝ} (hh : PositiveDensity h C A)
    (hu : u ∈ Ioo 0 (raw.mass h)) (y : R3) : ‖∇ (raw.q h u) y‖ ≤ raw.q h u y ^ 2 := by
  have ht := (radius_root hh hu y).1
  have hd := (radius_regular hh hu y).2.2
  have hcomp := (hasDerivAt_inv ht.ne').comp_hasFDerivAt y hd.hasFDerivAt
  have hgrad : HasGradientAt (raw.q h u) (-((raw.r h u y)^2)⁻¹ • ∇ (raw.r h u) y) y := by
    simp_rw [funext (q_eq_inv h u), hd.gradient]
    apply hcomp.congr_fderiv
    ext v
    simp
  rw [hgrad.gradient, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
    q_eq_inv, inv_pow]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg _)) (radius_grad_lt hh hu y).le

theorem l4 : L4Statement := by
  classical
  intro h C A hh
  let m := raw.mass h
  have hm : 0 < m := (densityIntegrability hh).2.2.1
  have hq (u : ℝ) (hu : u ∈ Ioo 0 m) : ContDiff ℝ 4 (raw.q h u) := by
    rw [funext (q_eq_inv h u)]
    exact contDiff_iff_contDiffAt.mpr fun y =>
      (((radius_regular hh hu y).1.comp y (contDiffAt_const.prodMk contDiffAt_id)).inv
        (radius_root hh hu y).1.ne')
  have hσ (u : ℝ) (hu : u ∈ Ioo 0 m) (y : R3) : raw.sigma h u y ∈ Ioc 0 1 := by
    have hc := radius_grad_lt hh hu y
    constructor <;> dsimp [Units.sigma] <;> nlinarith [sq_nonneg ‖∇ (raw.r h u) y‖,
      mul_self_lt_mul_self (norm_nonneg _) hc]
  have hM := measurable_radius hh
  have hqm : Measurable (fun p : ℝ × R3 => raw.q h p.1 p.2) := by
    simp_rw [q_eq_inv]
    exact hM.inv
  have hsm : Measurable (fun p : ℝ × R3 => raw.S h p.1 p.2) := by
    let Φ (p : ℝ × R3) := (p.2, raw.r h p.1 p.2)
    have hΦ : Measurable Φ := measurable_snd.prodMk hM
    have h4 : ContDiff ℝ 4 (raw.dxDensity h) := contDiff_const.mul hh.smooth
    have hP := (OneSided.A.flux_smooth (n := 4) h4).continuous.measurable.comp hΦ
    have hV := (OneSided.A.dipole_smooth (n := 4) h4).continuous.measurable.comp hΦ
    have hb := (sphere_smooth (n := 4) hh.smooth).1.continuous.measurable.comp hΦ
    let d (p : ℝ × R3) := -(raw.P h (Φ p).1 (Φ p).2)⁻¹ • raw.V h (Φ p).1 (Φ p).2
    have hd : Measurable d := hP.inv.neg.smul hV
    have H : Measurable (fun p : ℝ × R3 => if p.1 = 0 then h p.2 else if p.1 ∈ Ioo 0 m then
        sphereMean h (Φ p).1 (Φ p).2 * (1 - ‖d p‖^2) else 0) :=
      (hh.smooth.continuous.measurable.comp measurable_snd).ite
      (measurable_fst (measurableSet_singleton (0 : ℝ)))
      ((hb.mul ((measurable_const (a := (1 : ℝ))).sub (hd.norm.pow_const 2))).ite
        (measurable_fst (measurableSet_Ioo (a := 0) (b := m))) (measurable_const (a := (0 : ℝ))))
    convert H using 1
    funext p
    by_cases h0 : p.1 = 0
    · simp [Units.S, h0]
    by_cases hu : p.1 ∈ Ioo 0 m
    · simp only [Units.S, h0, ite_false, hu, ite_true, Units.sigma,
        (radius_regular hh hu p.2).2.2.gradient]
      rw [ite_eq_left (show p.1 ∈ Ioo 0 (raw.mass h) from hu)]
    · change p.1 ∉ Ioo 0 (raw.mass h) at hu
      simp [Units.S, h0, m, hu]
  refine ⟨fun y => ⟨(mass_profile hh y).1, (mass_profile hh y).2, radius_limits hh y⟩,
    fun p hp => (radius_regular hh hp p.2).1.contDiffWithinAt, ?_, hq,
    fun y => by simp [Units.q, Units.S], ?_, hqm, hsm, ?_, ?_, ?_⟩
  · intro u hu y
    obtain ⟨hr, he⟩ := radius_root hh hu y
    have hg : {t : ℝ | 0 < t ∧ raw.M h y t = u} = {raw.r h u y} := by
      ext s
      exact ⟨fun hs => (radius_eq_root hh hu hs.1 hs.2).symm, fun hs =>
        (mem_singleton_iff.mp hs) ▸ And.intro hr he⟩
    exact ⟨hg, hg ▸ singleton_nonempty _, hg ▸ bddBelow_singleton, hr, he, raw_P_pos hh y hr,
      (radius_regular hh hu y).2.1, (radius_regular hh hu y).2.2, radius_cap hh hu y,
      radius_grad_lt hh hu y, hσ u hu y⟩
  · intro s hs y
    have hn : s ∉ Ioo 0 (raw.mass h) := fun hx => hx.2.not_ge hs
    simp [Units.q, Units.S, hn, (hm.trans_le hs).ne']
  · intro u y
    by_cases h0 : u = 0
    · simpa [Units.S, h0] using And.intro (hh.pos y).le (hh.bounded y)
    by_cases hu : u ∈ Ioo 0 m
    · have hb : sphereMean h y (raw.r h u y) ≤ C := by
        calc
          _ ≤ ∫ _ : OneSided.A.Sphere, C ∂unitSphereMeasure := integral_mono
            (ballSlices_of_continuous hh.smooth.continuous y _).2.1 (integrable_const _) fun ω => hh.bounded _
          _ = _ := by simp
      have hn : 0 ≤ sphereMean h y (raw.r h u y) := integral_nonneg fun ω => (hh.pos _).le
      rw [Units.S, ite_eq_right h0, ite_eq_left hu]
      exact ⟨mul_nonneg hn (hσ _ hu y).1.le, (mul_le_of_le_one_right hn (hσ _ hu y).2).trans hb⟩
    · rw [Units.S, ite_eq_right h0, ite_eq_right hu]
      exact ⟨le_rfl, hh.cap_pos.le⟩
  · intro a ha R hR ht s hs y
    by_cases hi : s ∈ Ioo 0 m
    · have hpos := (radius_root hh hi y).1
      have hposR : 0 < R := lt_of_lt_of_le zero_lt_one hR
      refine ⟨?_, q_gradient_bound hh hi y⟩
      rw [q_eq_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hpos]
      by_cases hy : 2*R ≤ ‖y‖
      · have he := radius_far_lower hh hi hposR (ht.trans_le hs) y
        have hb : 4 ≤ qBound C a R := le_max_left _ _
        calc
          _ ≤ raw.r h s y * 4 := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left hb hpos.le
      · have hsmall : (a/C)^(1/3 : ℝ) ≤ raw.r h s y :=
          (Real.rpow_le_rpow (div_nonneg ha.1.le hh.cap_pos.le)
            (div_le_div_of_nonneg_right hs hh.cap_pos.le) (by norm_num)).trans (radius_cap hh hi y)
        have he : ((a/C)^(1/3 : ℝ))⁻¹ = (C/a)^(1/3 : ℝ) := by
          rw [← Real.inv_rpow (div_nonneg ha.1.le hh.cap_pos.le), inv_div]
        have hepos := Real.rpow_pos_of_pos (div_pos ha.1 hh.cap_pos) (1/3 : ℝ)
        have hmul : 1 ≤ raw.r h s y * (C/a)^(1/3 : ℝ) := by
          rw [← he, ← div_eq_mul_inv, le_div_iff₀ hepos, one_mul]
          exact hsmall
        calc
          1 + ‖y‖ ≤ (1+2*R)*1 := by linarith
          _ ≤ (1+2*R)*(raw.r h s y * (C/a)^(1/3 : ℝ)) := by gcongr
          _ = raw.r h s y * ((1+2*R)*(C/a)^(1/3 : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hpos.le
    · have hz : raw.q h s = fun _ => 0 := funext fun z => ite_eq_right hi
      have hb : 0 ≤ qBound C a R := (by norm_num : (0:ℝ) ≤ 4).trans (le_max_left _ _)
      simp [hz, div_nonneg hb (by positivity : 0 ≤ 1 + ‖y‖)]
  · intro a b R ha hab hbm hR ht s hs y
    have hi : s ∈ Ioo 0 m := ⟨ha.trans_le hs.1, hs.2.trans_lt hbm⟩
    have hp := zero_lt_one.trans_le hR
    have hl := radius_far_lower hh hi hp ((lt_min_iff.mp ht).1.trans_le hs.1) y
    have hr := radius_far_upper hh hi hp ((lt_min_iff.mp ht).2.trans_le (sub_le_sub_left hs.2 _)) y
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Stopping_sec

section LO_C0_X_Substitution_sec

open MeasureTheory Set Filter
open scoped ENNReal Topology
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space

private theorem pull_measurable {E : Type*} [MeasurableSpace E] [Zero E]
    {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) {θ : R3 × ℝ → E}
    (hθ : Measurable ((univ ×ˢ Ioi (0 : ℝ)).indicator θ)) :
    Measurable ((Ioo 0 (raw.mass h) ×ˢ (univ : Set R3)).indicator
      (fun p : ℝ × R3 => θ (p.2, raw.r h p.1 p.2))) := by
  classical
  have hm := (hθ.comp (measurable_snd.prodMk (measurable_radius hh))).indicator
    ((measurableSet_Ioo (a := 0) (b := raw.mass h)).prod (MeasurableSet.univ (α := R3)))
  convert hm using 1
  funext p
  by_cases hp : p.1 ∈ Ioo 0 (raw.mass h)
  · simp [hp, (radius_root hh hp p.2).1, Function.comp_def]
  · simp [hp]

private theorem signed_fiber {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (θ : R3 × ℝ → ℝ) (y : R3) :
    (IntegrableOn (fun t => θ (y,t) * raw.P h y t) (Ioi 0) ↔
      IntegrableOn (fun s => θ (y, raw.r h s y)) (Ioo 0 (raw.mass h))) ∧
    (∫ t in Ioi 0, θ (y,t) * raw.P h y t) = ∫ s in Ioo 0 (raw.mass h), θ (y,raw.r h s y) := by
  let g (s : ℝ) := θ (y, raw.r h s y)
  obtain ⟨hmono, hb⟩ := mass_profile hh y
  have hd (t : ℝ) (ht : t ∈ Ioi 0) := (raw_M_deriv hh.smooth.continuous y ht).hasDerivWithinAt (s := Ioi 0)
  have he : EqOn (fun t => θ (y,t) * raw.P h y t) (fun t => raw.P h y t • g (raw.M h y t)) (Ioi 0) :=
    fun t ht => by simp [g, radius_mass hh y ht, smul_eq_mul, mul_comm]
  rw [← hb.image_eq]
  exact ⟨(integrableOn_congr_fun he measurableSet_Ioi).trans
      (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi hd hmono.monotoneOn g).symm,
    (setIntegral_congr_fun measurableSet_Ioi he).trans
      (integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hmono.monotoneOn g).symm⟩

theorem l4Substitution : L4SubstitutionStatement := by
  classical
  intro h C A hh
  let pos := Ioi (0 : ℝ)
  let charges := Ioo 0 (raw.mass h)
  let dst := (volume.restrict charges).prod ν
  have : SFinite ν := by unfold Units.space; infer_instance
  have hP : Measurable (fun p : R3 × ℝ => raw.P h p.1 p.2) :=
    (OneSided.A.flux_smooth (n := 4) (h := raw.dxDensity h) (contDiff_const.mul hh.smooth)).continuous.measurable
  have hpn (t : ℝ) (y : R3) : 0 ≤ raw.P h y t := by
    rw [raw_P_eq]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => (hh.pos _).le)
  have hpos : ∀ᵐ p : R3 × ℝ ∂raw.cylinder, p.2 ∈ pos :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_restrict_mem measurableSet_Ioi)
  have hcharge : ∀ᵐ p : ℝ × R3 ∂dst, p.1 ∈ charges :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Ioo)
  constructor
  · intro θ hθ
    let pull (p : ℝ × R3) := θ (p.2, raw.r h p.1 p.2)
    let src (p : R3 × ℝ) := θ p * ENNReal.ofReal (raw.P h p.1 p.2)
    have hmeas := pull_measurable hh hθ
    have h1 : AEMeasurable src raw.cylinder := by
      apply (hθ.mul hP.ennreal_ofReal).aemeasurable.congr
      filter_upwards [hpos] with p hp
      simp [src, indicator_of_mem (show p ∈ univ ×ˢ pos from ⟨mem_univ _, hp⟩), pos] at *
    have h2 : AEMeasurable pull dst := by
      apply hmeas.aemeasurable.congr
      filter_upwards [hcharge] with p hp
      exact indicator_of_mem (show p ∈ charges ×ˢ (univ : Set R3) from ⟨hp, mem_univ _⟩) _
    have hf (y : R3) : (∫⁻ t in pos, src (y,t)) = ∫⁻ s in charges, pull (s,y) := by
      obtain ⟨hmono, hb⟩ := mass_profile hh y
      have hd (t : ℝ) (ht : t ∈ pos) := (raw_M_deriv hh.smooth.continuous y ht).hasDerivWithinAt (s := pos)
      rw [show charges = raw.M h y '' pos from hb.image_eq.symm,
        lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hd hmono.monotoneOn]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      dsimp [src, pull]
      rw [radius_mass hh y ht, mul_comm]
    refine ⟨hmeas, hf, ?_⟩
    exact (lintegral_prod src h1).trans ((lintegral_congr hf).trans (lintegral_prod_symm pull h2).symm)
  · intro θ hθ
    let pull (p : ℝ × R3) := θ (p.2, raw.r h p.1 p.2)
    let src (p : R3 × ℝ) := θ p * raw.P h p.1 p.2
    have h1 : AEStronglyMeasurable src raw.cylinder := by
      apply (hθ.mul hP).aestronglyMeasurable.congr
      filter_upwards [hpos] with p hp
      change (univ ×ˢ pos).indicator θ p * _ = _
      rw [indicator_of_mem (show p ∈ (univ : Set R3) ×ˢ pos from ⟨mem_univ _, hp⟩)]
    have h2 : AEStronglyMeasurable pull dst := by
      apply (pull_measurable hh hθ).aestronglyMeasurable.congr
      filter_upwards [hcharge] with p hp
      exact indicator_of_mem (show p ∈ charges ×ˢ (univ : Set R3) from ⟨hp, mem_univ _⟩) _
    have hf := signed_fiber hh θ
    have hn (y : R3) : (∫ t in pos, ‖src (y,t)‖) = ∫ s in charges, ‖pull (s,y)‖ := by
      simpa only [src, pull, norm_mul, Real.norm_of_nonneg (hpn _ _)] using
        (signed_fiber hh (fun p => ‖θ p‖) y).2
    have hi : Integrable src raw.cylinder ↔ Integrable pull dst := by
      change Integrable src (raw.space.prod (volume.restrict pos)) ↔ Integrable pull ((volume.restrict charges).prod ν)
      rw [integrable_prod_iff h1, integrable_prod_iff' h2]
      exact and_congr (eventually_congr (.of_forall fun y => (hf y).1))
        (Iff.of_eq (congrArg (fun f : R3 → ℝ => Integrable f raw.space) (funext hn)))
    refine ⟨fun y => ⟨(hf y).1, fun _ => (hf y).2⟩, hi, fun hs => ⟨?_, ?_⟩⟩
    · exact (integral_prod src hs).trans ((integral_congr_ae (.of_forall fun y => (hf y).2)).trans
        (integral_prod_symm pull (hi.mp hs)).symm)
    · filter_upwards [hs.prod_right_ae] with y hy
      exact ⟨⟨hy, (hf y).2⟩, (hf y).1.mp hy⟩

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Substitution_sec

section LO_C0_X_Charge_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.BlueprintVerify.StoppingRadiusReduction
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

theorem charge_value {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) {u : ℝ} (hu : 0 ≤ u) (y : R3) :
    IntegrableOn (fun t => min (raw.M h y t) u / t^2) (Ioi 0) ∧
    IntegrableOn (fun s => raw.q h s y) (Ioo 0 (min u (raw.mass h))) ∧
    raw.psi h u y = (2/3) * ∫ s in Ioo 0 (min u (raw.mass h)), raw.q h s y ∧
    raw.psi h u y ∈ Icc 0 (C^(1/3 : ℝ)*u^(2/3 : ℝ)) := by
  let m := raw.mass h
  let D := min u m
  have hm := (densityIntegrability hh).2.2.1
  have hD : 0 ≤ D := le_min hu hm.le
  let Q (s : ℝ) := raw.q h s y
  let κ (s : ℝ) := C^(1/3 : ℝ)*s^(-(1/3 : ℝ))
  have hκ : IntegrableOn κ (Ioo 0 D) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hD).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1/3 : ℝ) > -1))).const_mul _
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 D) : 0 ≤ Q s ∧ Q s ≤ κ s := by
    have hsm : s ∈ Ioo 0 (raw.mass h) := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have hr := (radius_root hh hsm y).1
    simp only [Q, Units.q, hsm, ite_true]
    refine ⟨(inv_pos.mpr hr).le, ?_⟩
    apply (inv_anti₀ (Real.rpow_pos_of_pos (div_pos hs.1 hh.cap_pos) _) (radius_cap hh hsm y)).trans_eq
    rw [Real.div_rpow hs.1.le hh.cap_pos.le, inv_div]
    simp only [κ, Real.rpow_neg hs.1.le, div_eq_mul_inv]
  have hQm : Measurable Q := (l4 hh).2.2.2.2.2.2.1.comp (measurable_id.prodMk measurable_const)
  have hQi : IntegrableOn Q (Ioo 0 D) := hκ.mono' hQm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
      simpa only [Real.norm_of_nonneg (hbound s hs).1] using (hbound s hs).2)
  let μ := (volume : Measure ℝ).restrict (Ioo 0 D)
  let η := (volume : Measure ℝ).restrict (Ioi 0)
  let F (p : ℝ × ℝ) : ℝ := if p.1 < raw.M h y p.2 then (p.2^2)⁻¹ else 0
  have Mcont := ballMass_continuous ((density_integrable_volume hh).const_mul (c^3)) y
  have hFm : Measurable F := (measurable_snd.pow_const 2).inv.ite
    (measurableSet_lt measurable_fst (Mcont.measurable.comp measurable_snd)) measurable_const
  have hn (s t : ℝ) : 0 ≤ F (s,t) := by dsimp [F]; split <;> positivity
  have hf (s : ℝ) (hs : s ∈ Ioo 0 D) : Integrates η (fun t => F (s,t)) (Q s) := by
    have hu' : s ∈ Ioo 0 m := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have ht := radius_root hh hu' y
    let r := raw.r h s y
    have he : (fun t => F (s,t)) =ᵐ[η] (Ioi r).indicator (fun t => (t^2)⁻¹) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht'
      have heq : s < raw.M h y t ↔ r < t := ht.2 ▸ (mass_profile hh y).1.lt_iff_lt ht.1 ht'
      simp only [F, indicator, mem_Ioi, heq]
    have hr := inverse_square_tail ht.1
    refine ⟨((IntegrableOn.integrable_indicator hr.1 measurableSet_Ioi).integrableOn).congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi ht.1.le)]
    exact hr.2.trans (ite_eq_left hu').symm
  have hi : Integrable F (μ.prod η) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun s hs => (hf s hs).1, hQi.congr ?_⟩
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    simp only [Real.norm_of_nonneg (hn _ _)]
    exact (hf s hs).2.symm
  have hs' (t : ℝ) (ht : 0 < t) : (∫ s, F (s,t) ∂μ) = min (raw.M h y t) u/t^2 := by
    have htM := (mass_profile hh y).2.mapsTo ht
    have hs : (Iio (raw.M h y t)) ∩ Ioo 0 D = Ioo 0 (min (raw.M h y t) u) := by
      ext s
      change (s < raw.M h y t ∧ 0 < s ∧ s < min u m) ↔ 0 < s ∧ s < min (raw.M h y t) u
      simp only [lt_min_iff]
      constructor
      · exact fun ⟨h1,h2,h3,_⟩ => ⟨h2,h1,h3⟩
      · exact fun ⟨h1,h2,h3⟩ => ⟨h2,h1,h3,h2.trans htM.2⟩
    change (∫ s, (Iio (raw.M h y t)).indicator (fun _ => (t^2)⁻¹) s ∂volume.restrict (Ioo 0 D)) = _
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hs,
      setIntegral_const, Real.volume_real_Ioo_of_le (le_min htM.1.le hu), sub_zero, smul_eq_mul, div_eq_mul_inv]
  have he := (ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))).mono hs'
  have hU : raw.U h u y = ∫ s, Q s ∂μ := by
    by_cases hpos : 0 < u
    · rw [Units.U, ite_eq_left hpos, ← integral_congr_ae he]
      exact (integral_integral_swap hi).symm.trans
        (integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => (hf s hs).2))
    · have hu' : u = 0 := le_antisymm (le_of_not_gt hpos) hu
      simp [Units.U, hu', μ, D, m, hm.le]
  have hψ : raw.psi h u y = (2/3)*∫ s, Q s ∂μ := congrArg ((2/3 : ℝ)*·) hU
  refine ⟨hi.integral_prod_right.congr he, hQi, hψ, ?_⟩
  rw [hψ]
  refine ⟨mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun s hs => (hbound s hs).1), ?_⟩
  have hle := setIntegral_mono_on hQi hκ measurableSet_Ioo (fun s hs => (hbound s hs).2)
  have hκ' : (∫ s in Ioo 0 D, κ s) = C^(1/3 : ℝ)*(D^(2/3 : ℝ)/(2/3)) := by
    simp only [κ, integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hD,
      integral_rpow (Or.inl (by norm_num : -(1/3 : ℝ) > -1))]
    norm_num
  rw [hκ'] at hle
  have hpow := Real.rpow_le_rpow hD (min_le_left u m) (by norm_num : (0:ℝ) ≤ 2/3)
  nlinarith [mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hh.cap_pos.le (1/3 : ℝ))]

theorem charge_derivative {h : R3 → ℝ} {C A u : ℝ} (hh : PositiveDensity h C A)
    (hu : u ∈ Ioo 0 (raw.mass h)) (y : R3) :
    HasDerivAt (fun s => raw.psi h s y) ((2/3)*raw.q h u y) u := by
  let Q (s : ℝ) := raw.q h s y
  have hQ : Measurable Q := (l4 hh).2.2.2.2.2.2.1.comp (measurable_id.prodMk measurable_const)
  have hR := (radius_regular hh hu y).2.1.continuousAt.inv₀ (radius_root hh hu y).1.ne'
  have hc : ContinuousAt Q u := hR.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
    exact ite_eq_left hs)
  have hi : IntervalIntegrable Q volume 0 u := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).mpr
    (by simpa only [min_eq_left hu.2.le] using (charge_value hh hu.1.le y).2.1)
  apply ((intervalIntegral.integral_hasDerivAt_right hi hQ.stronglyMeasurable.stronglyMeasurableAtFilter hc).const_mul
    (2/3 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
  simpa only [min_eq_left hs.2.le, intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
    using (charge_value hh hs.1.le y).2.2.1

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Charge_sec
