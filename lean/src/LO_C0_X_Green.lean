import LO_C0_X_Ball
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import LO_C0_W_Coulomb
import LO1486_S_Green
import LO1486_S_Site

/-!
# Consolidated module `LO_C0_X_Green`

Combines: `LO_C0_X_Gauss`, `LO_C0_X_MassFlux`, `LO_C0_X_Weak`, `LO_C0_X_Green`, `LO_C0_X_Trace`.
-/

section LO_C0_X_Gauss_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.BlueprintVerify.StoppingRadiusReduction
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

theorem spherical_gauss {U : R3 → ℝ} (hu : ContDiff ℝ 2 U) (y : R3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sphereMean U y) (ballMass (S.testLaplacian U) y t / (4*Real.pi*t^2)) t := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let d (i : Fin 3) (z : R3) := fderiv ℝ U z (e i)
  have hd (i) : ContDiff ℝ 1 (d i) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdd (i) : Continuous (fun z => fderiv ℝ (d i) z (e i)) :=
    ((hd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  let f (i : Fin 3) (ω : A.Sphere) := d i (y+t • (ω : R3))*inner ℝ (ω : R3) (e i)
  have hfi (i) : Integrable (f i) unitSphereMeasure := A.sphere_integrable (by
    have := (hd i).continuous; dsimp [f]; fun_prop)
  have he (ω : A.Sphere) : ∑ i, f i ω = fderiv ℝ U (y+t • (ω : R3)) (ω : R3) := by
    let L := fderiv ℝ U (y+t • (ω : R3))
    have hb := congrArg L (e.sum_repr' (ω : R3))
    calc
      _ = ∑ i, inner ℝ (e i) (ω:R3) * L (e i) := by
        apply Finset.sum_congr rfl
        intro i _
        change L (e i) * inner ℝ (ω:R3) (e i) = _
        rw [real_inner_comm (ω:R3), mul_comm]
      _ = _ := by simpa only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply] using hb
  have hmass : ballMass (S.testLaplacian U) y t =
      (4*Real.pi*t^2)*∫ ω : A.Sphere, fderiv ℝ U (y+t • (ω : R3)) (ω : R3) ∂unitSphereMeasure := by
    calc
      _ = ∑ i, ballMass (fun z => fderiv ℝ (d i) z (e i)) y t := by
        apply integral_finsetSum
        exact fun i _ => integrableOn_ball_of_continuous (hdd i) y t
      _ = ∑ i, (4*Real.pi*t^2)*∫ ω, f i ω ∂unitSphereMeasure := by
        apply Finset.sum_congr rfl
        intro i _
        exact (A.dipole_inner_ballMass A.gauss_ball (hd i) y (e i) ht).symm.trans
          (A.dipole_inner (hd i).continuous y (e i) t)
      _ = _ := by rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => hfi i]; simp_rw [he]
  apply (sphereMean_hasDerivAt (hu.of_le (by norm_num)) y t).congr_deriv
  rw [hmass]
  field_simp

theorem poisson_mean_deriv {U k : R3 → ℝ} (hu : ContDiff ℝ 2 U)
    (hk : ∀ y, k y = -S.testLaplacian U y / 3) (y : R3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sphereMean U y) (-(raw.M k y t / t^2)) t := by
  have he (z : R3) : raw.dxDensity k z = -(4*Real.pi)⁻¹ * S.testLaplacian U z := by
    change c^3 * k z = _
    rw [hk, c_cubed]
    ring
  apply (spherical_gauss hu y ht).congr_deriv
  simp only [Units.M, ballMass, he, integral_const_mul]
  ring

theorem sphereMean_vanishes {U : R3 → ℝ} {a b : ℝ} (hd : FieldDecay U a b) (y : R3) :
    Tendsto (sphereMean U y) atTop (𝓝 0) := by
  have ha : 0 ≤ a := by
    have h := (hd 0).1
    simpa using (abs_nonneg _).trans h
  have ht : Tendsto (fun t : ℝ => 1+t-‖y‖) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using (tendsto_atTop_add_const_right atTop (-‖y‖)
      (tendsto_atTop_add_const_left atTop 1 tendsto_id))
  have hlim : Tendsto (fun t : ℝ => a / (1+t-‖y‖)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_gt_atTop ‖y‖] with t ht
  have htp := (norm_nonneg y).trans_lt ht
  suffices H : ∀ᵐ ω : A.Sphere ∂unitSphereMeasure, ‖U (y+t • (ω:R3))‖ ≤ a/(1+t-‖y‖) by
    simpa only [sphereMean, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const H
  refine .of_forall fun ω : A.Sphere => ((hd _).1).trans ?_
  have hnorm : t ≤ ‖y+t • (ω : R3)‖+‖y‖ := by
    have he := norm_sub_le (y+t • (ω : R3)) y
    simpa [norm_smul, Real.norm_of_nonneg htp.le] using he
  exact div_le_div_of_nonneg_left ha (by linarith) (by linarith)

/-- The average of truncations at R and 2R gives a cutoff of height one on the
core and one half on the annulus. Its two boundary terms are spherical means. -/
private theorem green_shell {f g : ℝ → ℝ} (hc : Continuous f) (hi : IntegrableOn g (Ioi 0))
    (hd : ∀ t, 0 < t → HasDerivAt f (-(g t)) t) (hl : Tendsto f atTop (𝓝 0)) :
    (∫ t in Ioi (0:ℝ), g t) = f 0 := by
  let F (r : ℝ) := ∫ t in (0:ℝ)..r, g t
  have finite {r : ℝ} (hr : 0 < r) : F r = f 0 - f r := by
    have hneg : IntegrableOn (fun t => -(g t)) (Ioo 0 r) :=
      ((hi.mono_set Ioo_subset_Ioi_self).neg).congr_fun (fun _ _ => rfl) measurableSet_Ioo
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hc.continuousOn
      (fun t ht => hd t ht.1) ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mpr hneg)
    rw [intervalIntegral.integral_neg] at H
    dsimp [F]
    linarith only [H]
  have ht : Tendsto (fun r : ℝ => 2*r) atTop atTop := by
    simpa only [id_eq] using tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hF : Tendsto F atTop (𝓝 (∫ t in Ioi (0:ℝ), g t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have hcut := (hF.add (hF.comp ht)).div_const 2
  have hboundary := (tendsto_const_nhds (x := f 0)).sub ((hl.add (hl.comp ht)).div_const 2)
  have eq : (fun r : ℝ => (F r + F (2*r))/2) =ᶠ[atTop]
      fun r => f 0 - (f r + f (2*r))/2 := (eventually_gt_atTop (0:ℝ)).mono fun r hr => by
    dsimp only
    rw [finite hr, finite (by positivity : 0 < 2*r)]
    ring
  have H := tendsto_nhds_unique (hcut.congr' eq) hboundary
  linarith only [H]

theorem green_representation {U k : R3 → ℝ} {a b : ℝ} (hu : ContDiff ℝ 2 U) (hd : FieldDecay U a b)
    (hk : ∀ z, k z = -S.testLaplacian U z / 3) (hfin : CoulombFinite raw k) : U = raw.pot k := by
  funext y
  have hc : Continuous k := by
    rw [funext hk]
    have := S.testLaplacian_continuous hu
    fun_prop
  have hslice : Integrable (fun z => raw.dxDensity k z * ‖y-z‖⁻¹) volume := by
    have h := (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos c_pos 3))
      ENNReal.ofReal_ne_top).mp (hfin.2.2.2.1 y)
    simpa only [Units.dxDensity, mul_assoc] using h.const_mul (c^3)
  have hdm : Measurable (raw.dxDensity k) :=
    (by dsimp [Units.dxDensity]; fun_prop : Continuous (raw.dxDensity k)).measurable
  have hN := newton_layer (g := raw.dxDensity k) hdm y hslice
  have hzero : sphereMean U y 0 = U y := by simp [sphereMean]
  have hcont : Continuous (sphereMean U y) := by
    have := (sphere_smooth (n := 2) hu).1.continuous
    fun_prop
  have hft := green_shell hcont hN.1 (fun t ht => poisson_mean_deriv hu hk y ht) (sphereMean_vanishes hd y)
  rw [hzero] at hft
  exact hft.symm.trans hN.2

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Gauss_sec

section LO_C0_X_MassFlux_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.Blueprint.OneSided
open LiebOxford.BlueprintVerify.StoppingRadiusReduction
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

/-- Spherical flux recovers a nonnegative source's mass from the coefficient at infinity. -/
theorem source_mass_of_far {φ k : R3 → ℝ} {d : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hk : ∀ y, k y = -S.testLaplacian φ y / 3) (hn : ∀ y, 0 ≤ k y)
    (hfar : Tendsto (fun t : ℝ => t*sphereMean φ 0 t) atTop (𝓝 d)) :
    Integrates raw.space k d := by
  let f := sphereMean φ 0
  let M := raw.M k 0
  have hc : Continuous k := by
    rw [funext hk]
    have := S.testLaplacian_continuous hφ
    fun_prop
  have hdc : Continuous (raw.dxDensity k) := by dsimp [Units.dxDensity]; fun_prop
  have hb (r : ℝ) := integrableOn_ball_of_continuous hdc 0 r
  have hm : Monotone M := fun r s hrs => setIntegral_mono_set (hb s)
    (.of_forall fun z => mul_nonneg (pow_nonneg c_pos.le 3) (hn z))
    (ae_of_all _ fun z hz => ball_subset_ball hrs hz)
  have hfc : Continuous f := by
    have := (sphere_smooth (n := 2) hφ).1.continuous
    dsimp [f]
    fun_prop
  let H (r : ℝ) := 2*(r * f r) - (2*r) * f (2*r)
  have HH {r : ℝ} (hr : 0 < r) : M r ≤ H r ∧ H r ≤ M (2*r) := by
    obtain ⟨t, ht, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (fun s => -(M s / s^2))
      (show r < 2*r by linarith) hfc.continuousOn (fun s hs => poisson_mean_deriv hφ hk 0 (hr.trans hs.1))
      (fun s : ℝ => s⁻¹) (fun s => -(s^2)⁻¹) (continuousOn_id.inv₀ fun _ hs => (hr.trans_le hs.1).ne')
      (fun s hs => hasDerivAt_inv (hr.trans hs.1).ne')
    have hcoeff : (2*r)⁻¹-r⁻¹ = -(2*r)⁻¹ := by field_simp; ring
    change ((2*r)⁻¹-r⁻¹) * (-(M t / t^2)) = (f (2*r)-f r) * (-(t^2)⁻¹) at he
    rw [hcoeff, div_eq_mul_inv, neg_mul_neg, ← mul_assoc, mul_neg, ← neg_mul,
      mul_left_inj' (inv_ne_zero (pow_ne_zero 2 (hr.trans ht.1).ne'))] at he
    have eq : M t = H r := by
      rw [← div_eq_inv_mul] at he
      rw [div_eq_iff (by positivity : 2*r ≠ 0)] at he
      dsimp [H]
      linarith only [he]
    rw [← eq]
    exact ⟨hm ht.1.le, hm ht.2.le⟩
  have htwo : Tendsto (fun r : ℝ => 2*r) atTop atTop := by
    simpa only [id_eq] using tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hhalf : Tendsto (fun r : ℝ => r/2) atTop atTop := by
    simpa only [id_eq] using tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hH : Tendsto H atTop (𝓝 d) := by
    rw [← (show 2*d-d = d by ring)]
    exact (hfar.const_mul 2).sub (hfar.comp htwo)
  have hM : Tendsto M atTop (𝓝 d) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hH.comp hhalf) hH ((eventually_gt_atTop (0:ℝ)).mono fun r hr => by
      simpa only [Function.comp_apply, show 2*(r/2) = r by ring] using (HH (r := r/2) (by positivity)).2)
    ((eventually_gt_atTop (0:ℝ)).mono fun r hr => (HH hr).1)
  have cover : AECover volume (atTop : Filter ℝ) (ball (0:R3)) := aecover_ball tendsto_id
  have hn' : ∀ᵐ z ∂volume, 0 ≤ raw.dxDensity k z :=
    .of_forall fun z => mul_nonneg (pow_nonneg c_pos.le 3) (hn z)
  have hi := cover.integrable_of_integral_tendsto_of_nonneg_ae d hb hn' hM
  refine ⟨?_, (raw_mass_eq k).trans (cover.integral_eq_of_tendsto d hi hM)⟩
  have hi' := hi.const_mul (c^3)⁻¹
  apply Integrable.smul_measure (c := ENNReal.ofReal (c^3)) _ ENNReal.ofReal_ne_top
  simpa only [Units.dxDensity, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 c_pos.ne'), one_mul] using hi'

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_MassFlux_sec

section LO_C0_X_Weak_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

private def cutoffBump : ContDiffBump (0 : R3) := ⟨1, 2, by norm_num, by norm_num⟩

private theorem cutoff_tests {w : R3 → ℝ} {d₀ d₁ : ℝ} (hw : ContDiff ℝ 1 w) (hd : FieldDecay w d₀ d₁) :
    ∃ (v : ℕ → R3 → ℝ) (D : ℝ), (∀ n, ContDiff ℝ 1 (v n) ∧ HasCompactSupport (v n)) ∧
      (∀ n y, |v n y| ≤ d₀ ∧ ‖∇ (v n) y‖ ≤ D/(1+‖y‖)^2) ∧
      ∀ y, ∀ᶠ n in atTop, v n =ᶠ[𝓝 y] w := by
  let b := cutoffBump
  have hb : ContDiff ℝ 1 (b : R3 → ℝ) := b.contDiff
  obtain ⟨K, hK⟩ := (hb.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hK0 := (norm_nonneg _).trans (hK 0)
  have hd₀ : 0 ≤ d₀ := by simpa using (abs_nonneg _).trans (hd 0).1
  let χ (n : ℕ) (y : R3) := b ((S.cutoffRadius n)⁻¹ • y)
  let v (n : ℕ) := χ n * w
  have hc (n) : ContDiff ℝ 1 (χ n) :=
    hb.comp ((contDiff_id (E := R3) (𝕜 := ℝ)).const_smul (S.cutoffRadius n)⁻¹)
  have hn (n : ℕ) := zero_lt_one.trans_le (S.cutoffRadius_ge_one n)
  have hlarge {n : ℕ} {y : R3} (hy : 2*S.cutoffRadius n < ‖y‖) : χ n y = 0 := by
    apply b.zero_of_le_dist
    change 2 ≤ dist ((S.cutoffRadius n)⁻¹ • y) 0
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hn n).le), ← div_eq_inv_mul]
    exact (le_div_iff₀ (hn n)).mpr hy.le
  have hcs (n) : HasCompactSupport (χ n) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*S.cutoffRadius n))
    intro y hy
    by_contra h
    exact hy (hlarge (lt_of_not_ge (by simpa using h)))
  refine ⟨v, d₁+3*K*d₀, fun n => ⟨(hc n).mul hw, (hcs n).mul_right⟩, ?_, ?_⟩
  · intro n y
    let R := S.cutoffRadius n
    have hR : 0 < R := hn n
    have hN : 0 < 1+‖y‖ := by positivity
    have hc₀ : 0 ≤ χ n y := b.nonneg
    have hc₁ : χ n y ≤ 1 := b.le_one
    have hgrad : ‖∇ (χ n) y‖ ≤ 3*K/(1+‖y‖) := by
      by_cases hy : 2*R < ‖y‖
      · have he : χ n =ᶠ[𝓝 y] fun _ => 0 :=
          (show ∀ᶠ z in 𝓝 y, 2*R < ‖z‖ from continuous_norm.continuousAt (lt_mem_nhds hy)).mono
            fun _ hz => hlarge hz
        rw [he.gradient_eq, gradient_fun_const, norm_zero]
        positivity
      have hin : HasFDerivAt (fun z : R3 => R⁻¹ • z) (R⁻¹ • ContinuousLinearMap.id ℝ R3) y :=
        (hasFDerivAt_id (𝕜 := ℝ) y).const_smul (R⁻¹)
      have hχ := (hb.differentiable one_ne_zero (R⁻¹ • y)).hasFDerivAt.comp y hin
      change HasFDerivAt (χ n) _ y at hχ
      rw [gradient, hχ.fderiv, (InnerProductSpace.toDual ℝ R3).symm.norm_map]
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ContinuousLinearMap.norm_id, mul_one]
      apply (mul_le_mul_of_nonneg_right (hK _) (inv_nonneg.mpr hR.le)).trans
      rw [← div_eq_mul_inv, div_le_div_iff₀ hR hN]
      have hsc : 1+‖y‖ ≤ 3*R := by linarith [S.cutoffRadius_ge_one n]
      nlinarith [mul_le_mul_of_nonneg_left hsc hK0]
    constructor
    · change |χ n y * w y| ≤ d₀
      rw [abs_mul, abs_of_nonneg hc₀]
      apply (mul_le_of_le_one_left (abs_nonneg _) hc₁).trans
      exact (hd y).1.trans (div_le_self hd₀ (by linarith [norm_nonneg y]))
    · change ‖∇ (fun z => χ n z * w z) y‖ ≤ _
      rw [S.gradient_mul_of_differentiableAt ((hc n).differentiable one_ne_zero _) (hw.differentiable one_ne_zero _)]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₀]
      have h1 := (mul_le_of_le_one_left (norm_nonneg _) hc₁).trans (hd y).2
      have h2 := mul_le_mul (hd y).1 hgrad (norm_nonneg _) (div_nonneg hd₀ hN.le)
      change _ ≤ _ at h2
      calc
        _ ≤ d₁/(1+‖y‖)^2 + d₀/(1+‖y‖)*(3*K/(1+‖y‖)) := add_le_add h1 h2
        _ = _ := by simp only [div_eq_mul_inv, ← inv_pow]; ring
  · intro y
    filter_upwards [S.one_lt_cutoffRadius_eventually ‖y‖] with n hn'
    filter_upwards [continuous_norm.continuousAt (gt_mem_nhds hn')] with z hz
    have he : χ n z = 1 := by
      apply b.one_of_mem_closedBall
      change dist ((S.cutoffRadius n)⁻¹ • z) 0 ≤ 1
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hn n).le), ← div_eq_inv_mul]
      exact (div_le_one (hn n)).mpr hz.le
    simp [v, he]

private theorem integrable_inner_bound {U w : R3 → ℝ} {b d : ℝ} (hu : ContDiff ℝ 1 U)
    (hw : ContDiff ℝ 1 w) (hU : ∀ y, ‖∇ U y‖ ≤ b/(1+‖y‖)^2)
    (hW : ∀ y, ‖∇ w y‖ ≤ d/(1+‖y‖)^2) :
    Integrable (fun y => inner ℝ (∇ U y) (∇ w y)) raw.space ∧
    ∀ y, ‖inner ℝ (∇ U y) (∇ w y)‖ ≤ (b*d)*((1+‖y‖)^4)⁻¹ := by
  have hb : 0 ≤ b := by simpa using (norm_nonneg _).trans (hU 0)
  have bound (y : R3) : ‖inner ℝ (∇ U y) (∇ w y)‖ ≤ (b*d)*((1+‖y‖)^4)⁻¹ := by
    calc
      _ ≤ _ := abs_real_inner_le_norm (∇ U y) (∇ w y)
      _ ≤ b/(1+‖y‖)^2*(d/(1+‖y‖)^2) :=
        mul_le_mul (hU y) (hW y) (norm_nonneg _) (div_nonneg hb (sq_nonneg _))
      _ = _ := by simp only [div_eq_mul_inv, ← inv_pow]; ring
  refine ⟨?_, bound⟩
  apply Integrable.smul_measure (c := ENNReal.ofReal (c^3)) _ ENNReal.ofReal_ne_top
  exact (S.integrable_siteGradient_bound.const_mul (b*d)).mono'
    ((S.gradient_continuous hu).inner (S.gradient_continuous hw)).aestronglyMeasurable (.of_forall bound)

theorem extend_weak {U k w : R3 → ℝ} {a b d₀ d₁ : ℝ} (hu : ContDiff ℝ 1 U) (hU : FieldDecay U a b)
    (hk : Integrable k raw.space) (htest : ∀ v, ContDiff ℝ 1 v → HasCompactSupport v → WeakPair U k v)
    (hw : ContDiff ℝ 1 w) (hW : FieldDecay w d₀ d₁) : WeakPair U k w := by
  obtain ⟨v, D, hc, hbound, he⟩ := cutoff_tests hw hW
  have test (n : ℕ) := htest _ (hc n).1 (hc n).2
  have hI := integrable_inner_bound hu hw (fun y => (hU y).2) (fun y => (hW y).2)
  have hi (n) := integrable_inner_bound hu (hc n).1 (fun y => (hU y).2) (fun y => (hbound n y).2)
  have hd₀ : 0 ≤ d₀ := by simpa using (abs_nonneg _).trans (hW 0).1
  have hkw : Integrable (k*w) raw.space := by
    apply (hk.norm.mul_const d₀).mono' (hk.aestronglyMeasurable.mul hw.continuous.aestronglyMeasurable)
    refine .of_forall fun y => ?_
    change ‖k y * w y‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hW y).1.trans (div_le_self hd₀ (by linarith [norm_nonneg y]))) (norm_nonneg _)
  refine ⟨hkw, hI.1, ?_⟩
  have hk_lim : Tendsto (fun n => ∫ y, k y*v n y ∂raw.space) atTop (𝓝 (∫ y, k y*w y ∂raw.space)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖k y‖*d₀) (fun n => (test n).1.aestronglyMeasurable)
      (hk.norm.mul_const d₀) _ (.of_forall fun y => ?_)
    · exact fun n => .of_forall fun y => by
        change ‖k y * v n y‖ ≤ ‖k y‖ * d₀
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound n y).1 (norm_nonneg _)
    · exact tendsto_const_nhds.congr' ((he y).mono fun n hn => congrArg (k y * ·) hn.eq_of_nhds.symm)
  have hg_lim : Tendsto (fun n => ∫ y, inner ℝ (∇ U y) (∇ (v n) y) ∂raw.space) atTop
      (𝓝 (∫ y, inner ℝ (∇ U y) (∇ w y) ∂raw.space)) := by
    apply tendsto_integral_of_dominated_convergence (fun y : R3 => b*D*((1+‖y‖)^4)⁻¹)
      (fun n => (hi n).1.aestronglyMeasurable)
      ((S.integrable_siteGradient_bound.const_mul (b*D)).smul_measure ENNReal.ofReal_ne_top)
      (fun n => .of_forall (hi n).2) (.of_forall fun y => ?_)
    exact tendsto_const_nhds.congr' ((he y).mono fun n hn => congrArg (inner ℝ (∇ U y)) hn.gradient_eq.symm)
  exact tendsto_nhds_unique hg_lim ((hk_lim.const_mul 3).congr (fun n => (test n).2.2.symm))

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Weak_sec

section LO_C0_X_Green_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

private theorem compact_weak {U k w : R3 → ℝ} (hu : ContDiff ℝ 2 U) (hw : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) (hk : ∀ z, k z = -S.testLaplacian U z / 3) : WeakPair U k w := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let d (i : Fin 3) (z : R3) := fderiv ℝ U z (e i)
  let w' (i : Fin 3) (z : R3) := fderiv ℝ w z (e i)
  have hd (i) : ContDiff ℝ 1 (d i) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdd (i) : Continuous (fun z => fderiv ℝ (d i) z (e i)) :=
    ((hd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hw' (i) : Continuous (w' i) := (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi₁ (i) : Integrable (fun z => w' i z * d i z) volume :=
    ((hw' i).mul (hd i).continuous).integrable_of_hasCompactSupport (hs.fderiv_apply (𝕜 := ℝ) (e i)).mul_right
  have hi₂ (i) : Integrable (fun z => w z * fderiv ℝ (d i) z (e i)) volume :=
    (hw.continuous.mul (hdd i)).integrable_of_hasCompactSupport hs.mul_right
  have hi₃ (i) : Integrable (fun z => w z * d i z) volume :=
    (hw.continuous.mul (hd i).continuous).integrable_of_hasCompactSupport hs.mul_right
  have hparts (i) : (∫ z, w z * fderiv ℝ (d i) z (e i)) = -∫ z, w' i z * d i z :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi₁ i) (hi₂ i) (hi₃ i)
      (fun z _ => hw.differentiable one_ne_zero z) (fun z _ => (hd i).differentiable one_ne_zero z)
  have hre (z : R3) : ∑ i, w' i z * d i z = inner ℝ (∇ U z) (∇ w z) := by
    apply Eq.trans _ (e.sum_inner_mul_inner (∇ U z) (∇ w z))
    apply Finset.sum_congr rfl
    intro i _
    change _ = inner ℝ (∇ U z) (e i) * inner ℝ (e i) (∇ w z)
    rw [real_inner_comm (∇ w z) (e i), inner_gradient_left,
      inner_gradient_left]
    exact mul_comm _ _
  have hvol : (∫ z, w z * S.testLaplacian U z) = -∫ z, inner ℝ (∇ U z) (∇ w z) := by
    change (∫ z, w z * ∑ i, fderiv ℝ (d i) z (e i)) = _
    simp_rw [Finset.mul_sum, integral_finsetSum _ (fun i _ => hi₂ i), hparts, Finset.sum_neg_distrib]
    rw [← integral_finsetSum _ (fun i _ => hi₁ i)]
    exact congrArg Neg.neg (integral_congr_ae (.of_forall hre))
  have hk' : Continuous k := by rw [funext hk]; have := S.testLaplacian_continuous hu; fun_prop
  have hfield : Integrable (fun z => inner ℝ (∇ U z) (∇ w z)) volume := by
    simp_rw [← hre]
    exact integrable_finsetSum _ fun i _ => hi₁ i
  refine ⟨((hk'.mul hw.continuous).integrable_of_hasCompactSupport hs.mul_left).smul_measure ENNReal.ofReal_ne_top,
    hfield.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  have he (z : R3) : k z * w z = (-1/3 : ℝ)*(w z*S.testLaplacian U z) := by rw [hk]; ring
  simp only [Units.space, integral_smul_measure, smul_eq_mul, he, integral_const_mul, hvol]
  ring

theorem l5_of (h2 : L2Statement) : L5Statement := by
  intro U a b hu hU
  have fin {k : R3 → ℝ} (hk : Integrable k raw.space) (hb : ∃ B : ℝ, ∀ᵐ z ∂raw.space, |k z| ≤ B) :
      CoulombFinite raw k := by
    obtain ⟨B, hB⟩ := hb
    exact ((h2 raw).1 hk (le_max_left 0 B) (hB.mono fun z hz => hz.trans (le_max_right 0 B))).1
  constructor
  · intro k huc he hk hb
    have hf := fin hk hb
    exact ⟨hf, green_representation huc hU he hf, fun w hw hs => compact_weak huc hw hs he⟩
  · intro k hk ht
    refine ⟨fun w d₀ d₁ hc hb => extend_weak hu hU hk ht hc hb, ?_⟩
    intro hb he
    have hf := fin hk hb
    have hp := extend_weak hu hU hk ht hu hU
    have hsq : Integrable (fun y => ‖∇ U y‖^2) raw.space := by simpa only [real_inner_self_eq_norm_sq] using hp.2.1
    refine ⟨hf, (memLp_two_iff_integrable_sq_norm (S.gradient_continuous hu).aestronglyMeasurable).mpr hsq, hsq, ?_⟩
    have hE : 2 * raw.energy k = ∫ y, k y * U y ∂raw.space := by
      rw [Units.energy, DirectCoulomb_eq_bilinear hf.1, two_mul_DirectCoulombBilinear_eq_integral_mul_coulombPot
        hf.1 hf.1, Units.space, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg c_pos.le 3),
        smul_eq_mul, ← integral_const_mul, he]
      apply integral_congr_ae
      exact .of_forall fun z => mul_assoc _ _ _
    have htest := hp.2.2
    simp only [real_inner_self_eq_norm_sq] at htest
    linarith

theorem l5 : L5Statement := l5_of W.l2

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Green_sec

section LO_C0_X_Trace_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section

private abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ

def cartTrace : (R3 →L[ℝ] R3) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (innerSL ℝ (basis i)).comp (ContinuousLinearMap.apply ℝ R3 (basis i))

theorem div_trace (G : R3 → R3) (y : R3) :
    OneSided.A.spaceDiv G y = cartTrace (fderiv ℝ G y) := by
  simp only [OneSided.A.spaceDiv, cartTrace, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, innerSL_apply_apply, EuclideanSpace.basisFun_apply]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

theorem trace_rank_one (L : R3 →L[ℝ] ℝ) (v : R3) : cartTrace (L.smulRight v) = L v := by
  have h := congrArg L (basis.sum_repr' v)
  simpa only [cartTrace, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_smul_right, map_sum, map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply,
    mul_comm] using h

theorem laplace_gradient {U : R3 → ℝ} {G : R3 → R3} {D : R3 →L[ℝ] R3} {y : R3}
    (hU : ∀ z, HasGradientAt U (G z) z) (hG : HasFDerivAt G D y) :
    S.testLaplacian U y = cartTrace D := by
  change (∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ U z (basis i)) y (basis i)) = _
  have he (v : R3) : (fun z => fderiv ℝ U z v) = (innerSL ℝ v) ∘ G := by
    funext z
    rw [(hU z).hasFDerivAt.fderiv]
    simp only [InnerProductSpace.toDual_apply_apply, Function.comp_apply, innerSL_apply_apply]
    exact real_inner_comm _ _
  have hcomp (v : R3) : fderiv ℝ ((innerSL ℝ v) ∘ G) y = (innerSL ℝ v).comp D :=
    (((innerSL ℝ v).hasFDerivAt).comp y hG).fderiv
  simp only [he, hcomp, cartTrace, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

theorem moment_partial_cont {h : R3 → ℝ} (hh : ContDiff ℝ 4 h) :
    Continuous (fun p : R3 × ℝ => fderiv ℝ (fun z => sphereMoment h z p.2) p.1) := by
  let f (p : R3 × ℝ) := sphereMoment h p.1 p.2
  have hf : ContDiff ℝ 4 f := (sphere_smooth (n := 4) hh).2
  have he (p : R3 × ℝ) : fderiv ℝ (fun z => sphereMoment h z p.2) p.1 =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ R3 ℝ) := by
    have h1 : HasFDerivAt f (fderiv ℝ f p) (p.1, p.2) :=
      (hf.differentiable (by norm_num) (p.1, p.2)).hasFDerivAt
    have h2 : HasFDerivAt (fun z : R3 => (z, p.2)) (ContinuousLinearMap.inl ℝ R3 ℝ) p.1 :=
      hasFDerivAt_prodMk_left p.1 p.2
    exact (h1.comp p.1 h2).fderiv
  exact ((hf.continuous_fderiv (by norm_num)).clm_comp
    (continuous_const : Continuous fun _ : R3 × ℝ => ContinuousLinearMap.inl ℝ R3 ℝ)).congr
    fun p => (he p).symm

theorem moment_div_integral {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) (y : R3) {r : ℝ}
    (hr : 0 < r) : (∫ t in Ioo 0 r, OneSided.A.spaceDiv (fun z => sphereMoment h z t) y) =
      sphereMean h y r - h y := by
  let f (t : ℝ) := sphereMean h y t
  have hc : ContDiff ℝ 4 f := by
    have h1 := (sphere_smooth (n := 4) hh.smooth).1.comp ((contDiff_const (c := y)).prodMk contDiff_id)
    rw [Function.comp_def] at h1
    exact h1
  have dh (t : ℝ) (ht : 0 < t) := ((l3 hh).2.2.2.2.2.1 y t ht).2.2.2.2.2.2.1
  have he := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := r)
    (fun z _ => hc.differentiable (by norm_num) z)
    ((hc.continuous_deriv (by norm_num)).intervalIntegrable 0 r)
  rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo] at he
  rw [← (l3 hh).2.2.2.2.1 y |>.1]
  apply Eq.trans _ he
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => (dh t ht.1).deriv.symm

theorem laplace_sub {U V : R3 → ℝ} (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V) (y : R3) :
    S.testLaplacian (U-V) y = S.testLaplacian U y - S.testLaplacian V y := by
  have hd {q : R3 → ℝ} (hq : ContDiff ℝ 2 q) (v : R3) :
      Differentiable ℝ (fun z => fderiv ℝ q z v) :=
    ((hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  change (∑ i, fderiv ℝ (fun z => fderiv ℝ (U-V) z (basis i)) y (basis i)) = _ - _
  unfold S.testLaplacian
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [fderiv_sub (hU.differentiable (by norm_num) _) (hV.differentiable (by norm_num) _),
    sub_apply, fderiv_fun_sub (hd hU _ y) (hd hV _ y)]
  rfl

theorem laplace_scale {U : R3 → ℝ} (hU : ContDiff ℝ 2 U) (s : ℝ) (y : R3) :
    S.testLaplacian (fun z => s*U z) y = s * S.testLaplacian U y := by
  have hd (v : R3) : Differentiable ℝ (fun z => fderiv ℝ U z v) :=
    ((hU.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  change (∑ i, fderiv ℝ (fun z => fderiv ℝ (fun x => s*U x) z (basis i)) y (basis i)) = s * _
  unfold S.testLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [fderiv_const_mul (hU.differentiable (by norm_num) _) s, smul_apply, smul_eq_mul,
    fderiv_const_mul (hd _ y) s]
  rfl

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Trace_sec
