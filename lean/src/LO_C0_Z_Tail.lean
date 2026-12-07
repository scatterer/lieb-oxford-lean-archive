import LO_C0_Z_Pool
import LO1486_A_Calculus
import LO_C0_X_Ball
import LO_C0_X_Field
import LO_C0_X_Stopping

open MeasureTheory Set Filter
open scoped Topology ENNReal Gradient
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Z

noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space
local notation "Sphere" => Metric.sphere (0 : R3) 1

theorem bulk_pole {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) (x : R3) :
    sitePot (raw.dxDensity h) bulkLaw x x = 0 ∧
      Tendsto (sitePot (raw.dxDensity h) bulkLaw x) (𝓝[≠] x) (𝓝 ((3/2)*h x^(1/3 : ℝ))) := by
  refine ⟨by simp [sitePot], ?_⟩
  let d := fun y : R3 => ‖x-y‖
  let avg := fun y : R3 => ∫ z in Metric.ball (0:R3) 1, h (y+d y • z) ∂ν
  have hd : Continuous d := by dsimp only [d]; fun_prop
  have hdx : d x = 0 := by simp [d]
  have hdn : Tendsto d (𝓝[≠] x) (𝓝 0) := by
    simpa only [hdx] using hd.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] x ≤ 𝓝 x)
  have ha : Tendsto avg (𝓝[≠] x) (𝓝 (h x)) := by
    have hconst : (∫ _ in Metric.ball (0:R3) 1, h x ∂ν) = h x := by
      rw [setIntegral_const, measureReal_def, raw_ball_one, ENNReal.toReal_one, one_smul]
    rw [← hconst]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact Eventually.of_forall fun y =>
        (by have := hh.smooth.continuous; fun_prop : Continuous fun z : R3 => h (y + d y • z)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => ae_of_all _ fun z =>
        (Real.norm_of_nonneg (hh.pos _).le).trans_le (hh.bounded _)
    · exact integrableOn_const (by rw [raw_ball_one]; exact ENNReal.one_ne_top)
    · exact ae_of_all _ fun z => by
        have harg : Continuous (fun y : R3 => y+d y • z) := by fun_prop
        simpa only [hdx, zero_smul, add_zero, Function.comp_def] using
          ((hh.smooth.continuous.comp harg).continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[≠] x ≤ 𝓝 x))
  have hne : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  have hM {y : R3} (hy : y ≠ x) : raw.M h y (d y) = d y^3*avg y := by
    have hd0 : 0 < d y := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    unfold Units.M
    rw [OneSided.A.ballMass_unit _ _ hd0]
    dsimp [avg, Units.dxDensity]
    rw [Units.space, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg c_pos.le 3),
      smul_eq_mul, integral_const_mul]
  have hMLim : Tendsto (fun y => raw.M h y (d y)) (𝓝[≠] x) (𝓝 0) := by
    have hl := (hdn.pow 3).mul ha
    have he : (fun y => d y^3*avg y) =ᶠ[𝓝[≠] x] (fun y => raw.M h y (d y)) :=
      hne.mono fun y hy => (hM hy).symm
    simpa only [zero_pow (by norm_num : 3 ≠ 0), zero_mul] using hl.congr' he
  have hEventually : (fun y => (3/2)*avg y^(1/3 : ℝ) - d y^2*avg y/2)
      =ᶠ[𝓝[≠] x] sitePot (raw.dxDensity h) bulkLaw x := by
    filter_upwards [hne, hMLim.eventually (Iio_mem_nhds zero_lt_one)] with y hy hMy
    have hd0 : 0 < d y := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    have hav0 : 0 ≤ avg y := integral_nonneg fun _ => (hh.pos _).le
    have hdcube : (d y^3)^(1/3 : ℝ) = d y := by
      rw [← Real.rpow_natCast_mul hd0.le]
      norm_num
    have hm : raw.M h y (d y) ∈ Icc 0 1 := ⟨by rw [hM hy]; positivity, hMy.le⟩
    change _ = primF bulkLaw (raw.M h y (d y))/d y
    rw [OneSided.C.primF_bulk_of_Icc hm, hM hy, Real.mul_rpow (pow_nonneg hd0.le _) hav0, hdcube]
    field_simp [hd0.ne']
  have he := (((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).continuousAt.tendsto.comp ha).const_mul
    (3/2 : ℝ)).sub (((hdn.pow 2).mul ha).div_const (2:ℝ))
  simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_div, sub_zero] using he.congr' hEventually

private theorem tangent_ball_mass {h : R3 → ℝ} {C A κ : ℝ} (hh : PositiveDensity h C A)
    (hi : Integrable h ν) {x y : R3} (hd : 2 ≤ ‖x-y‖) (hκ : IsLeast (h '' Metric.closedBall x 2) κ) :
    κ ≤ raw.M h y ‖x-y‖ := by
  let d := ‖x-y‖
  let ω : R3 := d⁻¹ • (x-y)
  let z := x-ω
  have hd0 : 0 < d := (by norm_num : (0:ℝ) < 2).trans_le hd
  have hω : ‖ω‖ = 1 := by
    dsimp [ω]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd0.le), inv_mul_cancel₀ hd0.ne']
  have hx : x-y = d • ω := by
    rw [show d • ω = d • (d⁻¹ • (x-y)) from rfl, smul_smul, mul_inv_cancel₀ hd0.ne', one_smul]
  have hz : ‖z-y‖ = d-1 := by
    have h := show z-y = (d-1) • ω by
      dsimp [z]
      rw [sub_right_comm, hx, sub_smul, one_smul]
    rw [h, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((by norm_num : (1:ℝ) ≤ 2).trans hd)),
      hω, mul_one]
  have hball : Metric.ball z 1 ⊆ Metric.ball y d := by
    intro q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub q z y).trans_lt (by linarith)
  have hball₂ : Metric.ball z 1 ⊆ Metric.closedBall x 2 := by
    intro q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hzx : ‖z-x‖=1 := by dsimp [z]; rw [sub_right_comm, sub_self, zero_sub, norm_neg, hω]
    exact (norm_sub_le_norm_sub_add_norm_sub q z x).trans (by linarith)
  rw [raw_ballMass_eq]
  calc
    κ = ∫ _ in Metric.ball z 1, κ ∂ν := by
      rw [setIntegral_const, measureReal_def, raw_ball_one, ENNReal.toReal_one, one_smul]
    _ ≤ ∫ q in Metric.ball z 1, h q ∂ν := by
      apply setIntegral_mono_on (integrableOn_const (by rw [raw_ball_one]; exact ENNReal.one_ne_top))
        hi.integrableOn measurableSet_ball
      exact fun q hq => hκ.2 ⟨q, hball₂ hq, rfl⟩
    _ ≤ _ := by
      rw [← Measure.restrict_restrict_of_subset hball]
      exact setIntegral_le_integral hi.integrableOn (ae_of_all _ fun q => (hh.pos q).le)

private theorem cap_integral {b : ℝ} (hb : 0 ≤ b) :
    Integrates (volume.restrict (Ioo 0 b)) (fun s => s^2/(1+s)^8)
      (-(1/5:ℝ)/(1+b)^5 + (1/3)/(1+b)^6 - (1/7)/(1+b)^7 + 1/105) := by
  let f : ℝ → ℝ := fun s => s^2/(1+s)^8
  let F : ℝ → ℝ := fun s => -(1/5:ℝ)/(1+s)^5 + (1/3)/(1+s)^6 - (1/7)/(1+s)^7
  have hf : ContinuousOn f (Icc 0 b) :=
    (by fun_prop : Continuous (fun s : ℝ => s^2)).continuousOn.div
      (by fun_prop : Continuous (fun s : ℝ => (1+s)^8)).continuousOn
      (fun s hs => pow_ne_zero _ (by linarith [hs.1]))
  have hd (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivAt F (f s) s := by
    have hne : 1+s ≠ 0 := by linarith [hs.1]
    have H (n : ℕ) : HasDerivAt (fun t : ℝ => ((1+t)^n)⁻¹)
        (-(n*(1+s)^(n-1))/((1+s)^n)^2) s := by
      have ht := (((hasDerivAt_id s).const_add (1:ℝ)).pow n).inv (pow_ne_zero _ hne)
      exact ht.congr_deriv (by simp only [Pi.pow_apply, id_eq, mul_one, neg_div])
    have h := (((H 5).const_mul (-(1/5:ℝ))).add ((H 6).const_mul (1/3:ℝ))).sub
      ((H 7).const_mul (1/7:ℝ))
    exact (h.congr_of_eventuallyEq (.of_forall fun t => by
      simp only [F, Pi.sub_apply, Pi.add_apply, div_eq_mul_inv])).congr_deriv (by
      dsimp [f]
      norm_num
      field_simp [hne]
      ring)
  refine ⟨hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
  rw [integral_Ioo_as_interval hb, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s (by rwa [← uIcc_of_le hb])) (hf.intervalIntegrable_of_Icc hb)]
  dsimp [F]
  ring

private theorem cap_integral_le {b : ℝ} (hb : 0 ≤ b) :
    (∫ s in Ioo 0 b, s^2/(1+s)^8) ≤ 1/105 := by
  rw [(cap_integral hb).2]
  have hne : 0 < 1+b := by linarith
  have hpoly : 0 ≤ (1+b)^2/5-(1+b)/3+1/7 := by
    nlinarith [sq_nonneg b]
  have he : -(1/5:ℝ)/(1+b)^5 + (1/3)/(1+b)^6 - (1/7)/(1+b)^7 =
      -(((1+b)^2/5-(1+b)/3+1/7)/(1+b)^7) := by
    field_simp
    ring
  rw [he]
  linarith [div_nonneg hpoly (pow_nonneg hne.le 7)]

private theorem chord_cap_average (h3b : L3bStatement) {d : ℝ}
    (hd : 0 < d) (e : Sphere) :
    (∫ ω : Sphere, (d*‖(ω:R3)-(e:R3)‖)/(1+d*‖(ω:R3)-(e:R3)‖)^8 ∂unitSphereMeasure) ≤
      1/(210*d^2) := by
  let chord := fun ω : Sphere => d*‖(ω:R3)-(e:R3)‖
  let g := fun s : ℝ => s/(1+s)^8
  have hc : Continuous chord := by dsimp only [chord]; fun_prop
  have hc0 (ω : Sphere) : 0 ≤ chord ω := mul_nonneg hd.le (norm_nonneg _)
  have hgi : Integrable (fun ω => g (chord ω)) unitSphereMeasure :=
    OneSided.A.sphere_integrable (by
      dsimp only [g]
      fun_prop (disch := intro ω; exact pow_ne_zero _ (by linarith [hc0 ω])))
  have hgc : Measurable (fun s : ℝ => ENNReal.ofReal (g s)) := by dsimp [g]; fun_prop
  have hpush := (h3b d hd e).1 (fun s => ENNReal.ofReal (g s)) (hgc.indicator measurableSet_Icc)
  have he : (∫⁻ s in Ioo 0 (2*d), ENNReal.ofReal (g s)*ENNReal.ofReal s) =
      ∫⁻ s in Ioo 0 (2*d), ENNReal.ofReal (s^2/(1+s)^8) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [← ENNReal.ofReal_mul (div_nonneg hs.1.le (by positivity))]
    congr 1
    ring
  change (∫⁻ ω, ENNReal.ofReal (g (chord ω)) ∂unitSphereMeasure) = _ at hpush
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hgi
    (ae_of_all _ fun ω => div_nonneg (hc0 ω) (by positivity)),
    ← ofReal_integral_eq_lintegral_ofReal (cap_integral (by positivity : 0 ≤ 2*d)).1
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact div_nonneg (sq_nonneg _) (pow_nonneg (by linarith [hs.1]) _))] at hpush
  have hreal := congrArg ENNReal.toReal hpush
  have hnn1 : 0 ≤ ∫ x : Sphere, g (chord x) ∂unitSphereMeasure :=
    integral_nonneg fun ω => div_nonneg (hc0 ω) (by positivity)
  have hnn2 : 0 ≤ ∫ s in Ioo 0 (2*d), s^2/(1+s)^8 :=
    integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact div_nonneg (sq_nonneg _) (pow_nonneg (by linarith [hs.1]) _))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(2*d^2)),
    ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] at hreal
  change (∫ ω, g (chord ω) ∂unitSphereMeasure) ≤ _
  rw [hreal]
  calc
    _ ≤ (1/(2*d^2))*(1/105) := mul_le_mul_of_nonneg_left (cap_integral_le (by positivity)) (by positivity)
    _ = _ := by ring


private theorem density_shift_decay {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (x z : R3) :
    h z ≤ A*(1+‖x‖)^8/(1+‖z-x‖)^8 := by
  have hdec : h z ≤ A/(1+‖z‖)^8 :=
    (Real.le_norm_self _).trans (by simpa only [norm_iteratedFDeriv_zero] using hh.decay_bound 0 (by decide) z)
  have hle : 1+‖z-x‖ ≤ (1+‖z‖)*(1+‖x‖) := by
    nlinarith [norm_sub_le z x, mul_nonneg (norm_nonneg x) (norm_nonneg z)]
  apply hdec.trans
  calc
    _ = (A*(1+‖x‖)^8)/((1+‖z‖)*(1+‖x‖))^8 := by
      rw [mul_pow, mul_div_mul_right _ _ (by positivity)]
    _ ≤ _ := div_le_div_of_nonneg_left (by have := hh.decay_pos; positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hle 8)

private theorem angular_tail {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (h3b : L3bStatement) {x y : R3} {d : ℝ} (hd : 0 < d) (e : Sphere)
    (hx : x = y + d • (e : R3)) :
    ‖sphereMoment h y d - sphereMean h y d • (e:R3)‖ ≤ A*(1+‖x‖)^8/(210*d^3) := by
  let hhω := fun ω : Sphere => h (y+d • (ω:R3))
  let w := fun ω : Sphere => (ω:R3)-(e:R3)
  let g := fun ω : Sphere => (d*‖w ω‖)/(1+d*‖w ω‖)^8
  let D := A*(1+‖x‖)^8
  have hhc : Continuous hhω := by
    have := hh.smooth.continuous
    dsimp only [hhω]
    fun_prop
  have hwc : Continuous w := by dsimp only [w]; fun_prop
  have hwi : Integrable (fun ω => hhω ω • w ω) unitSphereMeasure :=
    OneSided.A.sphere_integrable (by fun_prop)
  have hgi : Integrable g unitSphereMeasure :=
    OneSided.A.sphere_integrable (by
      dsimp only [g]
      fun_prop (disch := intro ω; exact pow_ne_zero _ (by positivity)))
  have heq : sphereMoment h y d - sphereMean h y d • (e:R3) =
      ∫ ω : Sphere, hhω ω • w ω ∂unitSphereMeasure := by
    simp only [w, smul_sub]
    rw [integral_sub (OneSided.A.sphere_integrable (by fun_prop))
      (OneSided.A.sphere_integrable (by fun_prop)), integral_smul_const]
    rfl
  rw [heq]
  calc
    _ ≤ ∫ ω : Sphere, ‖hhω ω • w ω‖ ∂unitSphereMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ ω : Sphere, (D/d) * g ω ∂unitSphereMeasure := by
      refine integral_mono hwi.norm (hgi.const_mul _) fun ω => ?_
      have hdist : ‖(y+d • (ω:R3))-x‖ = d*‖w ω‖ := by
        rw [hx, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hd.le]
      rw [norm_smul, Real.norm_of_nonneg (hh.pos _).le]
      have h := density_shift_decay hh x (y+d • (ω:R3))
      rw [hdist] at h
      calc
        _ ≤ D/(1+d*‖w ω‖)^8 * ‖w ω‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
        _ = _ := by dsimp [g]; field_simp [hd.ne']
    _ ≤ (D/d) * (1/(210*d^2)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (chord_cap_average h3b hd e)
        (by dsimp [D]; have := hh.decay_pos; positivity)
    _ = _ := by dsimp [D]; ring_nf

theorem cutoff_tail {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (hden : DensityIntegrabilityStatement) (h3 : L3Statement) (h3b : L3bStatement)
    (h4 : L4Statement) (j : ℕ) (x : R3) :
    let f := (S.bulkCutoffLaw j).f
    let w := sitePot (raw.dxDensity h) f x
    MemLp (∇ w) 2 ν ∧ Integrable (fun y => ‖∇ w y‖^2) ν ∧
      ∃ κ : ℝ, IsLeast (h '' Metric.closedBall x 2) κ ∧ 0 < κ ∧ ∀ y, 2 ≤ ‖x-y‖ →
        κ ≤ raw.M h y ‖x-y‖ ∧
          ‖∇ w y‖ ≤ (1 + A*(1+‖x‖)^8 * κ ^ (-(2/3) : ℝ) / 140) / ‖x-y‖^2 := by
  dsimp only
  let L := S.bulkCutoffLaw j
  let w := sitePot (raw.dxDensity h) L.f x
  obtain ⟨hcont, hg, _⟩ := cutoff_site_regular hh h3 h4 j
  have hcx : x ∈ Metric.closedBall x 2 := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨κ, hκ⟩ := (isCompact_closedBall x 2).image hh.smooth.continuous |>.exists_isLeast
    ⟨h x, x, hcx, rfl⟩
  have hκ0 : 0 < κ := by obtain ⟨y, _, rfl⟩ := hκ.1; exact hh.pos y
  let D := 1 + A*(1+‖x‖)^8 * κ ^ (-(2/3) : ℝ) / 140
  have hD : 0 ≤ D := by
    dsimp [D]
    have := hh.decay_pos
    positivity
  have ht (y : R3) (hd : 2 ≤ ‖x-y‖) : κ ≤ raw.M h y ‖x-y‖ ∧ ‖∇ w y‖ ≤ D/‖x-y‖^2 := by
    let d := ‖x-y‖
    let M := raw.M h y d
    let ω : R3 := d⁻¹ • (x-y)
    have hd0 : 0 < d := (by norm_num : (0:ℝ) < 2).trans_le hd
    have hn : ‖ω‖ = 1 := by
      dsimp [ω]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd0.le), inv_mul_cancel₀ hd0.ne']
    have he : ω ∈ Sphere := by rw [Metric.mem_sphere, dist_zero_right, hn]
    let e : Sphere := ⟨ω, he⟩
    have hx : x=y+d • (e:R3) := by
      change x = y+d • (d⁻¹ • (x-y))
      rw [smul_smul, mul_inv_cancel₀ hd0.ne', one_smul, add_sub_cancel]
    have hM : κ ≤ M := tangent_ball_mass hh (hden hh).1 hd hκ
    have hgrad := (hg x y (sub_ne_zero.mp (norm_pos_iff.mp hd0))).gradient
    change ∇ w y = (primF L.f M/d^2) • ω +
        (3*d*L.f M) • (sphereMoment h y d-sphereMean h y d • ω) at hgrad
    have hFm := S.primF_mem_Icc L (hκ0.le.trans hM)
    have hfm : L.f M ≤ κ ^ (-(2/3) : ℝ)/2 := by
      refine (S.bulkCutoffLaw_le_bulkLaw j M).trans ?_
      by_cases hp : 0 < M ∧ M < 1
      · rw [bulkLaw, ite_eq_left hp]
        linarith [Real.rpow_le_rpow_of_nonpos hκ0 hM (by norm_num : -(2/3 : ℝ) ≤ 0)]
      · rw [bulkLaw, ite_eq_right hp]
        exact div_nonneg (Real.rpow_nonneg hκ0.le _) (by norm_num)
    have hangle := angular_tail hh h3b hd0 e hx
    have hangle' : ‖sphereMoment h y d-sphereMean h y d • ω‖ ≤ A*(1+‖x‖)^8/(210*d^3) := hangle
    refine ⟨hM, ?_⟩
    rw [hgrad]
    calc
      _ ≤ ‖(primF L.f M/d^2) • ω‖ +
          ‖(3*d*L.f M) • (sphereMoment h y d-sphereMean h y d • ω)‖ := norm_add_le _ _
      _ = (primF L.f M/d^2) + (3*d*L.f M) * ‖sphereMoment h y d-sphereMean h y d • ω‖ := by
        rw [norm_smul, hn, mul_one, norm_smul, Real.norm_of_nonneg (div_nonneg hFm.1 (sq_nonneg _)),
          Real.norm_of_nonneg (mul_nonneg (by positivity) (L.nonneg M))]
      _ ≤ 1/d^2+(3*d*(κ^(-(2/3):ℝ)/2))*(A*(1+‖x‖)^8/(210*d^3)) :=
        add_le_add (div_le_div_of_nonneg_right hFm.2 (sq_nonneg _))
          (mul_le_mul (mul_le_mul_of_nonneg_left hfm (by positivity)) hangle'
            (norm_nonneg _) (by positivity))
      _ = D/d^2 := by
        have hd3 : d / d ^ 3 = 1 / d ^ 2 := by
          rw [pow_succ', div_mul_eq_div_div, div_self hd0.ne']
        dsimp only [D]
        rw [add_div]
        congr 1
        calc
          (3 * d * (κ ^ (-(2 / 3) : ℝ) / 2)) * (A * (1 + ‖x‖) ^ 8 / (210 * d ^ 3))
              = (A * (1 + ‖x‖) ^ 8 * κ ^ (-(2 / 3) : ℝ) / 140) * (d / d ^ 3) := by ring
          _ = (A * (1 + ‖x‖) ^ 8 * κ ^ (-(2 / 3) : ℝ) / 140) * (1 / d ^ 2) := by rw [hd3]
          _ = (A * (1 + ‖x‖) ^ 8 * κ ^ (-(2 / 3) : ℝ) / 140) / d ^ 2 := by ring
  have hpair : Continuous (fun y : R3 => (x, y)) := continuous_const.prodMk continuous_id
  have hgCont' := (S.continuous_siteGradient hcont).comp hpair
  have hgCont : Continuous (∇ w) := hgCont'
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 2).image hgCont.norm |>.exists_isGreatest
    ⟨‖∇ w x‖, x, hcx, rfl⟩
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM.2 ⟨x, hcx, rfl⟩)
  let B := 9*(M+D)
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (add_nonneg hMn hD)
  have hglobal (y : R3) : ‖∇ w y‖ ≤ B/(1+‖x-y‖)^2 := by
    let d := ‖x-y‖
    have hd : 0 ≤ d := norm_nonneg _
    apply (le_div_iff₀ (by positivity : 0 < (1+d)^2)).mpr
    by_cases ht' : 2 ≤ d
    · have hle : (1+d)^2 ≤ 9*d^2 := by nlinarith [mul_nonneg (show 0 ≤ d-2 by linarith) hd]
      calc
        _ ≤ (D/d^2)*(9*d^2) := mul_le_mul (ht y ht').2 hle (by positivity) (by positivity)
        _ = 9*D := by
          have hd0 : d ≠ 0 := by linarith
          rw [mul_comm 9 (d ^ 2), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hd0), mul_comm]
        _ ≤ B := by dsimp [B]; linarith
    · have hby : y ∈ Metric.closedBall x 2 := by
        simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using (le_of_not_ge ht')
      have hle : (1+d)^2 ≤ 9 := by
        have h := pow_le_pow_left₀ (show 0 ≤ 1+d by positivity) (show 1+d ≤ 3 by linarith) 2
        norm_num at h
        exact h
      calc
        _ ≤ M*9 := mul_le_mul (hM.2 ⟨y, hby, rfl⟩) hle (by positivity) hMn
        _ ≤ B := by dsimp [B]; linarith
  have hi : Integrable (fun y => ‖∇ w y‖^2) ν := by
    have hf : Integrable (fun y : R3 => ((1+‖x-y‖)^4)⁻¹) ν := by
      apply integrable_raw_iff.mpr
      simpa only [← sub_eq_add_neg, norm_sub_rev x] using S.integrable_siteGradient_bound.comp_add_right (-x)
    refine (hf.const_mul (B^2)).mono' (hgCont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    convert pow_le_pow_left₀ (norm_nonneg _) (hglobal y) 2 using 1
    rw [div_pow]
    ring
  exact ⟨(memLp_two_iff_integrable_sq_norm hgCont.aestronglyMeasurable).mpr hi, hi, κ, hκ, hκ0, ht⟩

theorem l13_of (hden : DensityIntegrabilityStatement) (h3 : L3Statement) (h3b : L3bStatement)
    (h4 : L4Statement) (h4sub : L4SubstitutionStatement) (h6 : L6Statement) : L13Statement := by
  intro h C A hh
  obtain ⟨hmeas, hadm, hcap, hslice, hprod, hmass, hone, hnorm⟩ :=
    pool_admissible hh (hden hh).2.2.1.le h4 h6
  refine ⟨hmeas, hadm, hcap, hslice, hprod, hmass, hone, hnorm,
    site_gradient h3 h4 hh (fun _ => primF_bulk_hasDerivAt), bulk_pole hh, ?_,
    pooled_Q hh hden h3 h4 h4sub h6⟩
  intro j
  obtain ⟨hsmooth, hgrad, hsite⟩ := cutoff_site_regular hh h3 h4 j
  exact ⟨hsmooth, hgrad, hsite, cutoff_tail hh hden h3 h3b h4 j⟩

theorem l13 : L13Statement :=
  l13_of X.densityIntegrability X.l3 X.l3b X.l4 X.l4Substitution X.l6

end

end LiebOxford.Blueprint.C0.Z
