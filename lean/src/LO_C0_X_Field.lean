import LO_C0_Statement
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import LO_C0_X_Ball
import LO_C0_X_Stopping
import LO_C0_X_Green

/-!
# Consolidated module `LO_C0_X_Field`

Combines: `LO_C0_X_Chord`, `LO_C0_X_Decay`, `LO_C0_X_Far`, `LO_C0_X_StopLocal`, `LO_C0_X_Exhausted`, `LO_C0_X_Field`.
-/

section LO_C0_X_Chord_sec

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section

private lemma lintegral_radius {l : ℝ} (hl : 0 ≤ l) :
    (∫⁻ s in Ioo 0 l, ENNReal.ofReal s) = ENNReal.ofReal (l ^ 2 / 2) := by
  have hi : IntegrableOn (fun s : ℝ => s) (Ioo 0 l) :=
    (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hn : ∀ᵐ s ∂volume.restrict (Ioo 0 l), 0 ≤ s :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs => hs.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hl, integral_id]
  simp

theorem l3b : L3bStatement := by
  intro r hr e
  let chord (ω : A.Sphere) := r * ‖(ω : R3) - (e : R3)‖
  let μ : Measure ℝ := volume.restrict (Ioo 0 (2*r))
  let a := 1 / (2 * r^2)
  let η := ENNReal.ofReal a • μ.withDensity ENNReal.ofReal
  have ha : 0 < a := by dsimp [a]; positivity
  have h2r : 0 ≤ 2*r := by positivity
  have hn (ω : A.Sphere) : ‖(ω : R3)‖ = 1 := by simp
  have hc : Continuous chord := continuous_const.mul (continuous_subtype_val.sub continuous_const).norm
  have hrange (ω : A.Sphere) : chord ω ∈ Icc 0 (2*r) := by
    refine ⟨mul_nonneg hr.le (norm_nonneg _), ?_⟩
    have hN := norm_sub_le (ω : R3) (e : R3)
    rw [hn ω, hn e] at hN
    dsimp [chord]
    nlinarith [mul_le_mul_of_nonneg_left hN hr.le]
  have hμ : ∫⁻ s, ENNReal.ofReal s ∂μ = ENNReal.ofReal ((2*r)^2 / 2) := lintegral_radius h2r
  have : IsFiniteMeasure η := ⟨by
    simp only [η, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hμ]
    finiteness⟩
  have hmap : Measure.map chord unitSphereMeasure = η := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    have hne : r • (e : R3) ≠ 0 := smul_ne_zero hr.ne' (norm_pos_iff.mp (by rw [hn]; norm_num))
    have heq (ω : A.Sphere) : ‖r • (e : R3) - r • (ω : R3)‖ = chord ω := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, norm_sub_rev]
    have hs := spherical_slice_integral f.continuous hne hr
    simp only [heq, norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one, sub_self, abs_zero,
      ← two_mul r, intervalIntegral.integral_of_le h2r, integral_Ioc_eq_integral_Ioo] at hs
    rw [hs]
    change _ = ∫ s, f s ∂(ENNReal.ofReal a • μ.withDensity ENNReal.ofReal)
    rw [integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top) _]
    have hfactor : 1 / (2*r*r) = a := by dsimp [a]; ring
    rw [hfactor]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioo (a := 0) (b := 2*r))] with s hs
    simp [ENNReal.toReal_ofReal hs.1.le, smul_eq_mul]
  constructor
  · intro Θ hΘ
    let F := (Icc 0 (2*r)).indicator Θ
    calc
      _ = ∫⁻ ω, F (chord ω) ∂unitSphereMeasure := by
        apply lintegral_congr
        intro ω
        exact (indicator_of_mem (hrange ω) Θ).symm
      _ = ∫⁻ s, F s ∂η := by rw [← hmap, lintegral_map hΘ hc.measurable]
      _ = _ := by
        change (∫⁻ s, F s ∂(ENNReal.ofReal a • μ.withDensity ENNReal.ofReal)) = _
        rw [lintegral_smul_measure, smul_eq_mul,
          lintegral_withDensity_eq_lintegral_mul μ ENNReal.measurable_ofReal hΘ]
        congr 1
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
          (measurableSet_Ioo (a := 0) (b := 2*r))] with s hs
        change ENNReal.ofReal s * (Icc 0 (2*r)).indicator Θ s = _
        rw [indicator_of_mem (Ioo_subset_Icc_self hs), mul_comm]
  · intro l hl
    have heq : Iio l ∩ Ioo 0 (2*r) = Ioo 0 l := by
      ext s
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le hl.2⟩⟩
    have hcap : unitSphereMeasure {ω | chord ω < l} = ENNReal.ofReal (l^2 / (4*r^2)) := by
      change unitSphereMeasure (chord ⁻¹' Iio l) = _
      rw [← Measure.map_apply hc.measurable measurableSet_Iio, hmap]
      simp only [η, μ, smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, heq, lintegral_radius hl.1]
      rw [← ENNReal.ofReal_mul ha.le]
      congr 1
      dsimp [a]
      ring
    refine ⟨hcap, ?_⟩
    change ENNReal.ofReal _ * unitSphereMeasure {ω | chord ω < l} = _
    rw [hcap, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Chord_sec

section LO_C0_X_Decay_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.Blueprint.OneSided
open LiebOxford.BlueprintVerify.StoppingRadiusReduction
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

theorem moment_le_mean {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) (y : R3) (t : ℝ) :
    ‖sphereMoment h y t‖ ≤ sphereMean h y t := by
  rw [sphereMoment, sphereMean]
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [norm_smul, Real.norm_of_nonneg (hh.pos _).le, norm_eq_of_mem_sphere, mul_one]

theorem mean_integrable {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) (y : R3) :
    IntegrableOn (sphereMean h y) (Ioi 0) :=
  (radial_envelope (A*(1+‖y‖)^8)).mono'
    (((sphere_smooth (n := 4) hh.smooth).1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      simpa only [norm_iteratedFDeriv_zero] using (sphere_radial hh (le_refl ‖y‖) ht 0 (by decide)).1)

private theorem flux_total {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) (y : R3) :
    Integrates (volume.restrict (Ioi 0)) (raw.P h y) (raw.mass h) := by
  have hi : Integrable (raw.dxDensity h) volume := (density_integrable_volume hh).const_mul _
  have hlim : Tendsto (raw.M h y) atTop (𝓝 (raw.mass h)) := by
    rw [raw_mass_eq]
    exact (aecover_ball (x := y) (show Tendsto (fun r : ℝ => r) atTop atTop from tendsto_id)).integral_tendsto_of_countably_generated hi
  have hc : ContinuousWithinAt (raw.M h y) (Ici 0) 0 :=
    (ballMass_continuous hi y).continuousAt.continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) := raw_M_deriv hh.smooth.continuous y ht
  have hp (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) := (raw_P_pos hh y ht).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp hlim, ?_⟩
  simpa only [(l3 hh).2.2.2.2.1 y |>.2.2, sub_zero] using integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp hlim

private theorem split_decay {h : R3 → ℝ} {C A u d Z : ℝ} (hh : PositiveDensity h C A) (hu : 0 < u)
    (y : R3) (hd : 0 < d) (hZ : ∀ z, ‖z-y‖ ≤ d → h z ≤ Z) :
    raw.U h u y ≤ Z*d^2/2 + raw.mass h / d ∧
    (3:ℝ)*(∫ t in Ioi (0:ℝ), sphereMean h y t) ≤ 3*Z*d + raw.mass h/d^2 := by
  let m := raw.mass h
  let F (t : ℝ) := min (raw.M h y t) u / t^2
  let b := sphereMean h y
  have hbi := mean_integrable hh y
  have hi : IntegrableOn F (Ioi 0) := (charge_value hh hu.le y).1
  have hM (t : ℝ) (ht : 0 < t) := (mass_profile hh y).2.mapsTo ht
  have near (t : ℝ) (ht : t ∈ Ioc 0 d) : F t ≤ Z*t ∧ b t ≤ Z := by
    have hcap := raw_M_cap_on hh.smooth.continuous y ht.1.le (D := Z) fun z hz =>
      hZ z ((show ‖z-y‖ < t from hz).le.trans ht.2)
    refine ⟨?_, ?_⟩
    · apply (div_le_iff₀ (sq_pos_of_pos ht.1)).mpr
      exact (min_le_left _ _).trans (hcap.trans_eq (by ring))
    · have hb : ∀ ω : OneSided.A.Sphere, h (y+t • (ω:R3)) ≤ Z := fun ω => hZ _ (by
        simpa [norm_smul, Real.norm_of_nonneg ht.1.le] using ht.2)
      simpa only [b, sphereMean, integral_const, probReal_univ, one_smul] using
        (integral_mono (ballSlices_of_continuous hh.smooth.continuous y t).2.1 (integrable_const Z) hb)
  have hfnear : (∫ t in (0:ℝ)..d, F t) ≤ Z*d^2/2 := by
    rw [intervalIntegral.integral_of_le hd.le]
    apply (setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self)
      ((continuous_const.mul continuous_id : Continuous fun t : ℝ => Z * t).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      measurableSet_Ioc (fun t ht => (near t ht).1)).trans_eq
    rw [← intervalIntegral.integral_of_le hd.le]
    simp only [Pi.mul_apply]
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hftail : (∫ t in Ioi d, F t) ≤ m/d := by
    apply (setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi hd.le)) ((inverse_square_tail hd).1.const_mul m)
      measurableSet_Ioi (fun t ht => by
        change min (raw.M h y t) u / t^2 ≤ m*(t^2)⁻¹
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (hM _ (hd.trans ht)).2.le) (sq_nonneg _))).trans_eq
    rw [integral_const_mul, (inverse_square_tail hd).2, div_eq_mul_inv]
  have hbnear : (∫ t in (0:ℝ)..d, b t) ≤ d*Z := by
    rw [intervalIntegral.integral_of_le hd.le]
    exact (setIntegral_mono_on (hbi.mono_set Ioc_subset_Ioi_self) (integrable_const Z)
      measurableSet_Ioc (fun t ht => (near t ht).2)).trans_eq (by simp [Real.volume_real_Ioc_of_le hd.le])
  have P := flux_total hh y
  have hbtail : (∫ t in Ioi d, b t) ≤ (3*d^2)⁻¹*m := by
    have h := setIntegral_mono_on (hbi.mono_set (Ioi_subset_Ioi hd.le))
      ((IntegrableOn.mono_set P.1 (Ioi_subset_Ioi hd.le)).const_mul (3*d^2)⁻¹) measurableSet_Ioi (fun t ht => by
        change b t ≤ (3*d^2)⁻¹*raw.P h y t
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), raw_P_eq]
        have hpos : 0 ≤ b t := integral_nonneg fun _ => (hh.pos _).le
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le ht.le 2) hpos])
    apply h.trans
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp only [m]
    rw [← P.2]
    exact setIntegral_mono_set P.1 ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (raw_P_pos hh y ht).le)
      (.of_forall fun _ ht => hd.trans ht)
  rw [Units.U, ite_eq_left hu, ← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hd.le)),
    ← intervalIntegral.integral_interval_add_Ioi hbi (hbi.mono_set (Ioi_subset_Ioi hd.le))]
  refine ⟨add_le_add hfnear hftail, ?_⟩
  have h := add_le_add hbnear hbtail
  change 3*(_+_) ≤ _
  calc
    _ ≤ 3*(d*Z+(3*d^2)⁻¹*m) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by field_simp; ring

theorem stopped_decay {h : R3 → ℝ} {C A u : ℝ} (hh : PositiveDensity h C A) (hu : 0 < u)
    (hg : ∀ y, ‖∇ (raw.U h u) y‖ ≤ 3*(∫ t in Ioi (0:ℝ), sphereMean h y t)) :
    FieldDecay (raw.U h u) (greenBound (raw.mass h) A 1) (greenBound (raw.mass h) A 2) := by
  intro y
  let m := raw.mass h
  have hm := (densityIntegrability hh).2.2.1
  have he (z : R3) : h z ≤ A / (1+‖z‖)^8 := (Real.le_norm_self _).trans (by
    simpa only [norm_iteratedFDeriv_zero] using hh.decay_bound 0 (by decide) z)
  have choose : ∃ d Z : ℝ, 0 < d ∧ 1+‖y‖ ≤ 3*d ∧ Z*d^3 ≤ A ∧ ∀ z, ‖z-y‖ ≤ d → h z ≤ Z := by
    by_cases hy : ‖y‖ ≤ 2
    · refine ⟨1,A, by norm_num, by linarith, by simp, fun z _ => (he z).trans ?_⟩
      exact div_le_self hh.decay_pos.le (one_le_pow₀ (by linarith [norm_nonneg z]) )
    · let d := ‖y‖/2
      have hd : 1 ≤ d := by dsimp [d]; linarith
      have hd₀ := zero_lt_one.trans_le hd
      refine ⟨d, A/(1+d)^8, hd₀, by dsimp [d]; linarith, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hd₀.le (by linarith : d ≤ 1+d) 3).trans
          (pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 8))) hh.decay_pos.le
      · intro z hz
        have htri := norm_sub_le (z-y) z
        have hn : d ≤ ‖z‖ := by
          have hyy := norm_add_le (y-z) z
          rw [sub_add_cancel, norm_sub_rev] at hyy
          dsimp [d] at *
          linarith
        exact (he z).trans (div_le_div_of_nonneg_left hh.decay_pos.le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 8))
  obtain ⟨d,Z,hd,hy,hZ,hcap⟩ := choose
  obtain ⟨hv,hw⟩ := split_decay hh hu y hd hcap
  have hpos : 0 ≤ raw.U h u y := by
    have hh' := (charge_value hh hu.le y).2.2.2.1
    change 0 ≤ (2/3:ℝ)*raw.U h u y at hh'
    linarith
  rw [abs_of_nonneg hpos]
  constructor
  · have H : raw.U h u y*d ≤ m+3*A/2 := by
      have h := mul_le_mul_of_nonneg_right hv hd.le
      rw [add_mul, div_mul_cancel₀ _ hd.ne'] at h
      dsimp only [m]
      nlinarith [hh.decay_pos]
    rw [le_div_iff₀ (by positivity)]
    norm_num [greenBound]
    nlinarith [mul_le_mul_of_nonneg_left hy hpos]
  · have H : ‖∇ (raw.U h u) y‖*d^2 ≤ m+3*A := by
      have h := mul_le_mul_of_nonneg_right ((hg y).trans hw) (sq_nonneg d)
      rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne')] at h
      dsimp only [m]
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    norm_num [greenBound]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy 2) (norm_nonneg (∇ (raw.U h u) y))]

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Decay_sec

section LO_C0_X_Far_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

private theorem core_exists (A : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ R : ℝ, 1 ≤ R ∧ 3*A/(5*R^5) < a := by
  have hden : Tendsto (fun r : ℝ => 5*r^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).const_mul_atTop (by norm_num)
  have hlim : Tendsto (fun r : ℝ => 3*A/(5*r^5)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
  exact ((eventually_ge_atTop 1).and (hlim (gt_mem_nhds ha))).exists

private theorem reciprocal_asymptotic {h : R3 → ℝ} {C A s : ℝ} (hh : PositiveDensity h C A)
    (hs : s ∈ Ioo 0 (raw.mass h)) (ω : OneSided.A.Sphere) :
    Tendsto (fun t : ℝ => t * raw.q h s (t • (ω:R3))) atTop (𝓝 1) := by
  obtain ⟨R,hR,htail⟩ := core_exists A (lt_min hs.1 (sub_pos.mpr hs.2))
  have H := (l4 hh).2.2.2.2.2.2.2.2.2.2 s s R hs.1 le_rfl hs.2 hR htail s ⟨le_rfl,le_rfl⟩
  have hratio : Tendsto (fun t : ℝ => raw.r h s (t • (ω:R3)) / t) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (show Tendsto (fun t : ℝ => R/t) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hh' := H (t • (ω:R3))
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht.le] at hh'
    rw [Real.norm_eq_abs, div_sub_one ht.ne', abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right hh' ht.le
  convert hratio.inv₀ one_ne_zero using 1
  · funext t
    rw [Units.q, ite_eq_left hs, inv_div, div_eq_mul_inv]
  · simp

theorem far_difference {h : R3 → ℝ} {C A u : ℝ} (hh : PositiveDensity h C A) (hu : u ∈ Ioo 0 (raw.mass h)) :
    Tendsto (fun t : ℝ => t*sphereMean (raw.U h (raw.mass h)-raw.U h u) 0 t) atTop (𝓝 (raw.mass h-u)) := by
  let m := raw.mass h
  let μ := (volume : Measure ℝ).restrict (Ioo u m)
  let F (t : ℝ) (p : OneSided.A.Sphere × ℝ) := t*raw.q h p.2 (t • (p.1:R3))
  have he (z : R3) : raw.U h (raw.mass h) z - raw.U h u z = ∫ s, raw.q h s z ∂μ := by
    let Q (s : ℝ) := raw.q h s z
    have hfull := charge_value hh (le_of_lt (densityIntegrability hh).2.2.1) z
    have hu' := charge_value hh hu.1.le z
    have hi : IntegrableOn Q (Ioo 0 m) := by simpa only [min_self] using hfull.2.1
    have hi₁ : IntervalIntegrable Q volume 0 u := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).mpr
      (hi.mono_set (Ioo_subset_Ioo_right hu.2.le))
    have hi₂ : IntervalIntegrable Q volume u m := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mpr
      (hi.mono_set (Ioo_subset_Ioo_left hu.1.le))
    have add := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
    rw [intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.2.le,
      intervalIntegral.integral_of_le (hu.1.trans hu.2).le] at add
    simp only [integral_Ioc_eq_integral_Ioo] at add
    have hmval := hfull.2.2.1
    have huval := hu'.2.2.1
    simp only [Units.psi, min_self, min_eq_left hu.2.le] at hmval huval
    change raw.U h m z - raw.U h u z = ∫ s in Ioo u m, Q s
    change (2/3:ℝ)*raw.U h m z = (2/3)*∫ s in Ioo 0 m, Q s at hmval
    change (2/3:ℝ)*raw.U h u z = (2/3)*∫ s in Ioo 0 u, Q s at huval
    linarith only [add,hmval,huval]
  obtain ⟨R,hR,hcore⟩ := core_exists A hu.1
  let B := qBound C u R
  have hB : 0 ≤ B := (by norm_num : (0:ℝ) ≤ 4).trans (le_max_left _ _)
  have hmem : ∀ᵐ p ∂unitSphereMeasure.prod μ, p.2 ∈ Ioo u m :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have fm (t : ℝ) : Measurable (F t) := measurable_const.mul
    ((l4 hh).2.2.2.2.2.2.1.comp (measurable_snd.prodMk ((measurable_subtype_coe.comp measurable_fst).const_smul t)))
  have bd {t : ℝ} (ht : 0 ≤ t) : ∀ᵐ p ∂unitSphereMeasure.prod μ, ‖F t p‖ ≤ B := by
    filter_upwards [hmem] with p hp
    have hs : p.2 ∈ Ioo 0 (raw.mass h) := ⟨hu.1.trans hp.1,hp.2⟩
    have hq : 0 ≤ raw.q h p.2 (t • (p.1:R3)) := by
      rw [Units.q, ite_eq_left hs]; exact inv_nonneg.mpr (radius_root hh hs _).1.le
    have bound := ((l4 hh).2.2.2.2.2.2.2.2.2.1 u hu R hR hcore p.2 hp.1.le (t • (p.1:R3))).1
    rw [norm_smul, Real.norm_of_nonneg ht, norm_eq_of_mem_sphere, mul_one] at bound
    change ‖t*raw.q h p.2 (t • (p.1:R3))‖ ≤ B
    rw [Real.norm_of_nonneg (mul_nonneg ht hq)]
    calc
      _ ≤ t*(B/(1+t)) := mul_le_mul_of_nonneg_left bound ht
      _ ≤ B := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have hc := tendsto_integral_filter_of_dominated_convergence (μ := unitSphereMeasure.prod μ)
    (F := F) (f := fun _ => (1:ℝ)) (fun _ => B) (.of_forall fun t => (fm t).aestronglyMeasurable)
    ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => bd ht) (integrable_const _)
    (hmem.mono fun p hp => reciprocal_asymptotic hh ⟨hu.1.trans hp.1,hp.2⟩ p.1)
  have htotal : (∫ _ : OneSided.A.Sphere × ℝ, (1:ℝ) ∂unitSphereMeasure.prod μ) = m-u := by
    rw [integral_prod _ (integrable_const _)]
    simp [μ]
    exact hu.2.le
  rw [htotal] at hc
  apply hc.congr' ((eventually_ge_atTop (0:ℝ)).mono _)
  intro t ht
  rw [integral_prod _ (Integrable.of_bound (fm t).aestronglyMeasurable B (bd ht))]
  simp only [F, integral_const_mul, sphereMean, zero_add, Pi.sub_apply]
  simp_rw [← he]

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Far_sec

section LO_C0_X_StopLocal_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

theorem stopped_split {h : R3 → ℝ} {C A u : ℝ} (hh : PositiveDensity h C A) (hu : u ∈ Ioo 0 (raw.mass h))
    (y : R3) : raw.U h u y = primitive (massKernel h) (y,raw.r h u y) + u / raw.r h u y := by
  let r := raw.r h u y
  have hr := radius_root hh hu y
  have hm := (mass_profile hh y).1.monotoneOn
  have hi := (charge_value hh hu.1.le y).1
  rw [Units.U, ite_eq_left hu.1, ← intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi hr.1.le))]
  congr 1
  · rw [primitive, intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [massKernel_pos_eq h y hs.1, min_eq_left]
    exact (hm hs.1 hr.1 hs.2).trans_eq hr.2
  · calc
      _ = ∫ t in Ioi r, u * (t^2)⁻¹ := setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        rw [min_eq_right (hr.2 ▸ hm hr.1 (hr.1.trans ht) ht.le), div_eq_mul_inv]
      _ = _ := by rw [integral_const_mul, (inverse_square_tail hr.1).2, div_eq_mul_inv]

private theorem stopped_reg {h : R3 → ℝ} {C A u : ℝ} (hh : PositiveDensity h C A)
    (hu : u ∈ Ioo 0 (raw.mass h)) : ContDiff ℝ 4 (raw.U h u) := by
  let r := raw.r h u
  let K := massKernel h
  have ht (y) := (radius_root hh hu y).1
  have hr : ContDiff ℝ 4 r := contDiff_iff_contDiffAt.mpr fun y =>
    (radius_regular hh hu y).1.comp y ((contDiffAt_const (c := u)).prodMk contDiffAt_id)
  have hK : ContDiff ℝ 4 K := massKernel_smooth hh.smooth
  have hcomp : ContDiff ℝ 4 (fun y => (y, r y)) := contDiff_id.prodMk hr
  have hU := funext (stopped_split hh hu)
  rw [hU]
  have h1 := (primitive_smooth (n := 4) hK).comp hcomp
  rw [Function.comp_def] at h1
  exact h1.add ((contDiff_const (c := u)).div hr (fun y => (ht y).ne'))

private theorem stopped_grad_int {h : R3 → ℝ} (hh : ContDiff ℝ 4 h) (y : R3) {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioo 0 t, fderiv ℝ (fun z => massKernel h (z, s)) y) =
      innerSL ℝ ((3 : ℝ) • primitive (fun p : R3 × ℝ => sphereMoment h p.1 p.2) (y, t)) := by
  have ha : ContDiff ℝ 4 (fun p : R3 × ℝ => sphereMoment h p.1 p.2) := (sphere_smooth (n := 4) hh).2
  have hmc : Continuous (sphereMoment h y) :=
    (ha.continuous.comp ((continuous_const (y := y)).prodMk continuous_id)).congr fun s => by
      simp only [Function.comp_apply, id_eq]
  have him : IntegrableOn (sphereMoment h y) (Ioo 0 t) :=
    (hmc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hfm1 : IntegrableOn (fun s => (InnerProductSpace.toDual ℝ R3) ((3 : ℝ) • sphereMoment h y s)) (Ioo 0 t) :=
    (((InnerProductSpace.toDual ℝ R3).continuous.comp (hmc.const_smul (3 : ℝ))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hfm : IntegrableOn (fun s => fderiv ℝ (fun z => massKernel h (z, s)) y) (Ioo 0 t) :=
    hfm1.congr_fun (fun s hs => ((massKernel_gradient (hh.of_le (by norm_num)) y hs.1).hasFDerivAt.fderiv).symm)
      measurableSet_Ioo
  ext v
  rw [ContinuousLinearMap.integral_apply hfm, innerSL_apply_apply, real_inner_smul_left]
  have Gval : primitive (fun p : R3 × ℝ => sphereMoment h p.1 p.2) (y, t) =
      ∫ s in Ioo 0 t, sphereMoment h y s := by
    simp only [primitive, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  rw [Gval, real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ), ← (innerSL ℝ v).integral_comp_comm him,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [(massKernel_gradient (hh.of_le (by norm_num)) y hs.1).hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, innerSL_apply_apply, real_inner_comm]

private theorem stopped_grad {h : R3 → ℝ} {C A u : ℝ} (hh : PositiveDensity h C A)
    (hu : u ∈ Ioo 0 (raw.mass h)) (y : R3) :
    HasGradientAt (raw.U h u) ((3 : ℝ) • primitive (fun p : R3 × ℝ => sphereMoment h p.1 p.2) (y, raw.r h u y)) y := by
  let r := raw.r h u
  let K := massKernel h
  have ht := (radius_root hh hu y).1
  have hroot := (radius_root hh hu y).2
  have hr : ContDiff ℝ 4 r := contDiff_iff_contDiffAt.mpr fun z =>
    (radius_regular hh hu z).1.comp z ((contDiffAt_const (c := u)).prodMk contDiffAt_id)
  have hrd := (hr.differentiable (by norm_num) y).hasFDerivAt
  have hK : ContDiff ℝ 4 K := massKernel_smooth hh.smooth
  have hU := funext (stopped_split hh hu)
  have hprim := (primitive_derivative (hK.of_le (by norm_num)) y ht).comp y
    ((hasFDerivAt_id y).prodMk hrd)
  have hprim' : HasFDerivAt (fun z => primitive K (z, r z)) _ y :=
    hprim.congr_of_eventuallyEq (.of_forall fun _ => by simp only [Function.comp_apply, id_eq])
  have hinv : HasFDerivAt (fun z => (r z)⁻¹) (-(r y ^ 2)⁻¹ • fderiv ℝ r y) y := by
    have h1 := (hasDerivAt_inv ht.ne').comp_hasFDerivAt y hrd
    refine (h1.congr_of_eventuallyEq (.of_forall fun _ => by simp only [Function.comp_apply, r])).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, r]
  have hinv_u : HasFDerivAt (fun z => u * (r z)⁻¹) (u • (-(r y ^ 2)⁻¹ • fderiv ℝ r y)) y :=
    (hinv.const_smul u).congr_of_eventuallyEq (.of_forall fun _ => by simp only [Pi.smul_apply, smul_eq_mul])
  have he := stopped_grad_int hh.smooth y ht
  rw [hU]
  simp_rw [div_eq_mul_inv]
  apply ((hprim'.add hinv_u).congr_of_eventuallyEq
    (.of_forall fun _ => by simp only [Pi.add_apply, K, r])).congr_fderiv
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_apply, smul_eq_mul, K, r, he,
    massKernel_pos_eq h y ht, hroot, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  ring

theorem stopped_local {h : R3 → ℝ} {C A u : ℝ} (hh : PositiveDensity h C A)
    (hu : u ∈ Ioo 0 (raw.mass h)) :
    ContDiff ℝ 2 (raw.U h u) ∧ ∀ y,
      HasGradientAt (raw.U h u) ((3 : ℝ) • ∫ t in Ioo 0 (raw.r h u y), sphereMoment h y t) y ∧
      -S.testLaplacian (raw.U h u) y = 3*(h y - raw.S h u y) := by
  let r := raw.r h u
  let b := sphereMean h
  let a (p : R3 × ℝ) := sphereMoment h p.1 p.2
  have ht (y) := (radius_root hh hu y).1
  have hr : ContDiff ℝ 4 r := contDiff_iff_contDiffAt.mpr fun y =>
    (radius_regular hh hu y).1.comp y ((contDiffAt_const (c := u)).prodMk contDiffAt_id)
  have hrd (y) := (hr.differentiable (by norm_num) y).hasFDerivAt
  have ha : ContDiff ℝ 4 a := (sphere_smooth (n := 4) hh.smooth).2
  let G (y : R3) := (3 : ℝ) • primitive a (y, r y)
  have Gval (y : R3) : G y = (3 : ℝ) • ∫ t in Ioo 0 (r y), sphereMoment h y t := by
    simp only [G, primitive, r, intervalIntegral.integral_of_le (ht y).le, integral_Ioc_eq_integral_Ioo, a]
  have grad (y : R3) : HasGradientAt (raw.U h u) (G y) y := stopped_grad hh hu y
  refine ⟨(stopped_reg hh hu).of_le (by norm_num), fun y => ⟨Gval y ▸ grad y, ?_⟩⟩
  let D (s : ℝ) := fderiv ℝ (fun z => sphereMoment h z s) y
  have hiD : IntegrableOn D (Ioo 0 (r y)) :=
    (((moment_partial_cont hh.smooth).comp ((continuous_const (y := y)).prodMk continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hprim := (primitive_derivative (ha.of_le (by norm_num)) y (ht y)).comp y
    ((hasFDerivAt_id y).prodMk (hrd y))
  have hG : HasFDerivAt G ((3:ℝ) • ((∫ s in Ioo 0 (r y), D s) + (fderiv ℝ r y).smulRight (a (y,r y)))) y := by
    apply ((hprim.const_smul (3:ℝ)).congr_of_eventuallyEq
      (.of_forall fun _ => by simp only [G, Pi.smul_apply, Function.comp_apply, id_eq])).congr_fderiv
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self]
    rfl
  rw [laplace_gradient grad hG, map_smul, smul_eq_mul, map_add, trace_rank_one,
    ← cartTrace.integral_comp_comm hiD]
  have hv (s : ℝ) : cartTrace (D s) = OneSided.A.spaceDiv (fun z => sphereMoment h z s) y := (div_trace _ _).symm
  simp_rw [hv]
  rw [moment_div_integral hh y (ht y)]
  have rd := (radius_regular hh hu y).2.2
  have hmul : a (y,r y) = -(b y (r y)) • ∇ r y := by
    have hp := raw_P_pos hh y (ht y)
    have hp' : b y (r y) ≠ 0 := by
      intro hz
      rw [raw_P_eq, show sphereMean h y (raw.r h u y) = 0 from hz, mul_zero] at hp
      exact hp.false
    rw [rd.gradient, raw_P_eq, raw_V_eq, smul_smul, smul_smul]
    dsimp only [a, b, r]
    have E : -sphereMean h y (raw.r h u y) * -(3 * raw.r h u y ^ 2 * sphereMean h y (raw.r h u y))⁻¹ *
        (3 * raw.r h u y ^ 2) = 1 := by
      have hne : sphereMean h y (raw.r h u y) ≠ 0 := hp'
      field_simp [hne, (ht y).ne']
    rw [E, one_smul]
  rw [← inner_gradient_left, hmul, real_inner_smul_right,
    real_inner_self_eq_norm_sq, Units.S, ite_eq_right hu.1.ne', ite_eq_left hu, Units.sigma]
  dsimp only [b, r]
  ring

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_StopLocal_sec

section LO_C0_X_Exhausted_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient ENNReal
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

theorem exhausted_local (h2 : L2Statement) {h : R3 → ℝ} {C A u : ℝ} (hh : PositiveDensity h C A)
    (hu : raw.mass h ≤ u) : raw.U h u = raw.pot h ∧ ContDiff ℝ 2 (raw.U h u) ∧ ∀ y,
      IntegrableOn (sphereMoment h y) (Ioi 0) ∧
      HasGradientAt (raw.U h u) ((3 : ℝ) • ∫ t in Ioi (0:ℝ), sphereMoment h y t) y ∧
      -S.testLaplacian (raw.U h u) y = 3 * h y := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let K := massKernel h
  let a := sphereMoment h
  let D (z : R3) (t : ℝ) := fderiv ℝ (fun y => a y t) z
  let G (z : R3) := (3:ℝ) • ∫ t, a z t ∂μ
  have hclass := densityIntegrability hh
  have hfin := ((h2 raw).1 hclass.1 hh.cap_pos.le (.of_forall fun z => by
    simpa only [abs_of_pos (hh.pos z)] using hh.bounded z)).1
  have hρ (y : R3) : Integrable (fun z => raw.dxDensity h z * ‖y-z‖⁻¹) volume := by
    have H := (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos c_pos 3))
      ENNReal.ofReal_ne_top).mp (hfin.2.2.2.1 y)
    simpa only [Units.dxDensity, mul_assoc] using H.const_mul (c^3)
  have hdm : Measurable (raw.dxDensity h) :=
    (by have := hh.smooth.continuous; dsimp [Units.dxDensity]; fun_prop : Continuous (raw.dxDensity h)).measurable
  have lay (y : R3) := newton_layer (g := raw.dxDensity h) hdm y (hρ y)
  have aeμ : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hKi (y : R3) : Integrable (fun t => K (y,t)) μ :=
    (lay y).1.congr (aeμ.mono (fun t ht => (massKernel_pos_eq h y ht).symm))
  have eqU (y : R3) : raw.U h u y = ∫ t, K (y,t) ∂μ := by
    rw [Units.U, ite_eq_left (hclass.2.2.1.trans_le hu)]
    apply integral_congr_ae (aeμ.mono _)
    intro t ht
    dsimp only [K]
    rw [min_eq_left (((mass_profile hh y).2.mapsTo ht).2.le.trans hu), massKernel_pos_eq h y ht]
  have hK := (massKernel_smooth hh.smooth).continuous
  have ha := (sphere_smooth (n := 4) hh.smooth).2
  have hD := moment_partial_cont hh.smooth
  let k (y : R3) := A*(1+(1+‖y‖))^8
  have hb {x y : R3} (hy : y ∈ ball x 1) {t : ℝ} (ht : 0 < t) :
      ‖a y t‖ ≤ k x/(1+t)^8 ∧ ‖D y t‖ ≤ k x/(1+t)^8 := by
    have he := norm_add_le (y-x) x
    have hn : ‖y‖ ≤ 1+‖x‖ := by
      rw [sub_add_cancel] at he
      linarith [he, show ‖y - x‖ < 1 from hy]
    exact ⟨by simpa only [norm_iteratedFDeriv_zero] using (sphere_radial hh hn ht 0 (by decide)).2,
      by simpa only [norm_iteratedFDeriv_one] using (sphere_radial hh hn ht 1 (by decide)).2⟩
  have ai (y : R3) : Integrable (a y) μ := (radial_envelope (k y)).mono'
    (ha.continuous.comp ((continuous_const (y := y)).prodMk continuous_id)).aestronglyMeasurable
    (aeμ.mono fun _ ht => (hb (mem_ball_self zero_lt_one) ht).1)
  have Di (y : R3) : Integrable (D y) μ := (radial_envelope (k y)).mono'
    (hD.comp ((continuous_const (y := y)).prodMk continuous_id)).aestronglyMeasurable
    (aeμ.mono fun _ ht => (hb (mem_ball_self zero_lt_one) ht).2)
  have dG (y : R3) : HasFDerivAt G ((3:ℝ) • ∫ t, D y t ∂μ) y := by
    apply HasFDerivAt.const_smul _ (3:ℝ)
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F' := D)
      (ball_mem_nhds y zero_lt_one) (.of_forall fun x => (ai x).aestronglyMeasurable)
      (ai y) (Di y).aestronglyMeasurable (aeμ.mono fun t ht x hx => (hb hx ht).2) (radial_envelope (k y))
    refine .of_forall fun t x _ => ?_
    have h1 := ha.comp (contDiff_id.prodMk (contDiff_const (c := t)))
    exact (h1.differentiable (by norm_num) x).hasFDerivAt
  have cG : ContDiff ℝ 1 G := by
    apply contDiff_one_iff_hasFDerivAt.mpr
    refine ⟨_, Continuous.const_smul (continuous_iff_continuousAt.mpr fun y => ?_) (3 : ℝ), dG⟩
    apply continuousAt_of_dominated (.of_forall fun x => (Di x).aestronglyMeasurable)
      (Filter.Eventually.mono (ball_mem_nhds y zero_lt_one) fun x hx => aeμ.mono fun t ht => (hb hx ht).2)
      (radial_envelope (k y))
    exact .of_forall fun t => (hD.comp (continuous_id.prodMk (continuous_const (y := t)))).continuousAt
  have grad (y : R3) : HasGradientAt (raw.U h u) (G y) y := by
    rw [funext eqU]
    let dK (x : R3) (t : ℝ) := innerSL ℝ ((3:ℝ) • a x t)
    have cm (x : R3) : Continuous (dK x) := by have := ha.continuous; dsimp [dK]; fun_prop
    have H := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := fun x t => K (x,t)) (F' := dK)
      (ball_mem_nhds y zero_lt_one) (.of_forall fun x => (hK.comp ((continuous_const (y := x)).prodMk continuous_id)).aestronglyMeasurable)
      (hKi y) (cm y).aestronglyMeasurable (bound := fun t => 3*(k y/(1+t)^8))
      (aeμ.mono (fun t ht x hx => by
        change ‖(InnerProductSpace.toDual ℝ R3) ((3:ℝ) • a x t)‖ ≤ _
        rw [(InnerProductSpace.toDual ℝ R3).norm_map, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
        exact mul_le_mul_of_nonneg_left (hb hx ht).1 (by norm_num)))
      ((radial_envelope (k y)).const_mul 3) (aeμ.mono fun t ht x _ =>
        (massKernel_gradient (hh.smooth.of_le (by norm_num)) x ht).hasFDerivAt)
    apply H.congr_fderiv
    let L : R3 →L[ℝ] (R3 →L[ℝ] ℝ) := innerSL ℝ
    change (∫ t, L ((3:ℝ) • a y t) ∂μ) = (InnerProductSpace.toDual ℝ R3) (G y)
    simp_rw [map_smul]
    rw [integral_smul, L.integral_comp_comm (ai y), ← map_smul]
    exact ContinuousLinearMap.ext fun v => by
      dsimp only [L, G]
      rw [InnerProductSpace.toDual_apply_apply]
      exact innerSL_apply_apply (𝕜 := ℝ) (E := R3) _ v
  refine ⟨funext fun y => (eqU y).trans ((integral_congr_ae (aeμ.mono fun t ht => massKernel_pos_eq h y ht)).trans (lay y).2),
    contDiff_succ_iff_hasFDerivAt.mpr ⟨_, (innerSL ℝ).contDiff.comp cG, fun y => (grad y).hasFDerivAt⟩, ?_⟩
  intro y
  refine ⟨ai y, grad y, ?_⟩
  have hbm : Continuous (sphereMean h y) := by
    have := (sphere_smooth (n := 4) hh.smooth).1.continuous
    fun_prop
  have htend : Tendsto (sphereMean h y) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => A * (1 + ‖y‖) ^ 8 / (1 + t) ^ 8) _
      (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 8 ≠ 0)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simpa only [norm_iteratedFDeriv_zero] using (sphere_radial hh (le_refl ‖y‖) ht 0 (by decide)).1
  have he (t : ℝ) : OneSided.A.spaceDiv (fun z => sphereMoment h z t) y = cartTrace (D y t) := div_trace _ _
  have hv := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f := sphereMean h y) hbm.continuousWithinAt
    (fun t ht => (((l3 hh).2.2.2.2.2.1 y t ht).2.2.2.2.2.2.1).congr_deriv (he t))
    (cartTrace.integrable_comp (Di y)) htend
  rw [laplace_gradient grad (dG y), map_smul, smul_eq_mul, ← cartTrace.integral_comp_comm (Di y)]
  change (∫ t, cartTrace (D y t) ∂μ) = _ at hv
  rw [hv, (l3 hh).2.2.2.2.1 y |>.1]
  ring

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Exhausted_sec

section LO_C0_X_Field_sec

open MeasureTheory Set Filter Metric
open scoped Topology Gradient
open LiebOxford.Blueprint.OneSided
namespace LiebOxford.Blueprint.C0.X
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw)

private theorem psi_gradient {h : R3 → ℝ} {u : ℝ} {y w : R3} (hg : HasGradientAt (raw.U h u) ((3:ℝ) • w) y) :
    ∇ (raw.psi h u) y = (2:ℝ) • w := by
  apply HasGradientAt.gradient
  apply (hg.hasFDerivAt.const_mul (2/3 : ℝ)).congr_fderiv
  ext v
  simp
  ring

private theorem field_info (h2 : L2Statement) {h : R3 → ℝ} {C A u : ℝ} (hh : PositiveDensity h C A) (hu : 0 ≤ u) :
    ContDiff ℝ 2 (raw.U h u) ∧ FieldDecay (raw.U h u) (greenBound (raw.mass h) A 1) (greenBound (raw.mass h) A 2) ∧
    ∀ y, -S.testLaplacian (raw.U h u) y = 3*(h y-raw.S h u y) ∧
      (u ∈ Ioo 0 (raw.mass h) → IntegrableOn (sphereMoment h y) (Ioo 0 (raw.r h u y)) ∧
        ∇ (raw.psi h u) y = (2:ℝ) • ∫ t in Ioo 0 (raw.r h u y), sphereMoment h y t) ∧
      (raw.mass h ≤ u → raw.psi h u y = (2/3)*raw.pot h y ∧ IntegrableOn (sphereMoment h y) (Ioi 0) ∧
        ∇ (raw.psi h u) y = (2:ℝ) • ∫ t in Ioi (0:ℝ), sphereMoment h y t) := by
  have hm := (densityIntegrability hh).2.2.1
  rcases hu.eq_or_lt with hz|hp
  · subst u
    have hzero : raw.U h 0 = fun _ => 0 := by funext y; simp [Units.U]
    rw [hzero]
    refine ⟨contDiff_const, fun y => ?_, fun y => ?_⟩
    · have hA := hh.decay_pos
      simp only [gradient_fun_const, norm_zero, abs_zero, greenBound]
      constructor <;> norm_num <;> positivity
    · have hLap : S.testLaplacian (fun _ : R3 => (0:ℝ)) y = 0 := by
        simpa only [zero_mul] using laplace_scale (U := fun _ : R3 => (0 : ℝ)) contDiff_const 0 y
      simp [hLap, Units.S, hm.not_ge]
  have major (y : R3) {s : Set ℝ} (hs : s ⊆ Ioi 0) (hi : IntegrableOn (sphereMoment h y) s) :
      ‖∫ t in s, sphereMoment h y t‖ ≤ ∫ t in Ioi (0:ℝ), sphereMean h y t := by
    have hb := mean_integrable hh y
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono hi.norm (hb.mono_set hs) (moment_le_mean hh y)).trans
    exact setIntegral_mono_set hb (.of_forall fun _ => integral_nonneg fun _ => (hh.pos _).le) (.of_forall fun _ => @hs _)
  by_cases hi : u < raw.mass h
  · have hin : u ∈ Ioo 0 (raw.mass h) := ⟨hp,hi⟩
    have H := stopped_local hh hin
    have him (y : R3) : IntegrableOn (sphereMoment h y) (Ioo 0 (raw.r h u y)) :=
      ((((sphere_smooth (n := 4) hh.smooth).2.continuous.comp
        ((continuous_const (y := y)).prodMk continuous_id)).congr fun s => by
          simp only [Function.comp_apply, id_eq]).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    refine ⟨H.1, stopped_decay hh hp (fun y => ?_), fun y => ⟨(H.2 y).2,
      fun _ => ⟨him y, psi_gradient (H.2 y).1⟩, fun hmu => False.elim (hi.not_ge hmu)⟩⟩
    rw [(H.2 y).1.gradient, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    exact mul_le_mul_of_nonneg_left (major y Ioo_subset_Ioi_self (him y)) (by norm_num)
  · have he := le_of_not_gt hi
    have H := exhausted_local h2 hh he
    refine ⟨H.2.1, stopped_decay hh hp (fun y => ?_), fun y => ⟨?_,
      fun hx => False.elim (hi hx.2), fun _ => ⟨congrArg ((2/3 : ℝ)*·) (congrFun H.1 y), (H.2.2 y).1,
        psi_gradient (H.2.2 y).2.1⟩⟩⟩
    · rw [(H.2.2 y).2.1.gradient, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
      exact mul_le_mul_of_nonneg_left (major y Subset.rfl (H.2.2 y).1) (by norm_num)
    · simpa only [((l4 hh).2.2.2.2.2.1 u he y).2, sub_zero] using (H.2.2 y).2.2

private theorem field_measurable (h2 : L2Statement) {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A) :
    Measurable (fun p : ℝ × R3 => raw.psi h p.1 p.2) ∧ Measurable (fun p : ℝ × R3 => ∇ (raw.psi h p.1) p.2) := by
  classical
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (p : (ℝ × R3) × ℝ) := min (p.2^2 * massKernel h (p.1.2,p.2)) p.1.1 / p.2^2
  have mf : Measurable F := ((measurable_snd.pow_const 2).mul ((massKernel_smooth hh.smooth).continuous.measurable.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).min (measurable_fst.comp measurable_fst) |>.div
    (measurable_snd.pow_const 2)
  have posM : MeasurableSet {p : ℝ × R3 | 0 < p.1} :=
    measurable_fst (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
  constructor
  · have H : Measurable (fun p : ℝ × R3 => (2/3:ℝ)*(if 0 < p.1 then ∫ t, F (p,t) ∂μ else 0)) :=
      measurable_const.mul ((mf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.ite posM measurable_const)
    convert H using 1
    funext p
    unfold Units.psi Units.U
    congr 1
    split_ifs
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only [F]
      rw [massKernel_pos_eq h p.2 ht, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht.ne')]
    · rfl
  · let a (p : R3 × ℝ) := sphereMoment h p.1 p.2
    have ha : ContDiff ℝ 4 a := (sphere_smooth (n := 4) hh.smooth).2
    let R (p : ℝ × R3) := (p.2,raw.r h p.1 p.2)
    have mr : Measurable R := measurable_snd.prodMk (measurable_radius hh)
    have ma := (primitive_smooth (n := 4) ha).continuous.measurable.comp mr
    have mt : Measurable (fun p : ℝ × R3 => ∫ t, a (p.2, t) ∂μ) :=
      (ha.continuous.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.comp measurable_snd
    have H : Measurable (fun p : ℝ × R3 => if 0 < p.1 then if p.1 < raw.mass h then
      (2:ℝ) • primitive a (R p) else (2:ℝ) • ∫ t, a (p.2,t) ∂μ else 0) :=
      ((ma.const_smul (2 : ℝ)).ite (measurable_fst (measurableSet_Iio : MeasurableSet (Iio (raw.mass h))))
        (mt.const_smul (2 : ℝ))).ite posM measurable_const
    convert H using 1
    funext p
    split_ifs with hp hm
    · have h := ((field_info h2 hh hp.le).2.2 p.2).2.1 ⟨hp,hm⟩
      simpa only [primitive, R, intervalIntegral.integral_of_le (radius_root hh ⟨hp,hm⟩ p.2).1.le,
        integral_Ioc_eq_integral_Ioo] using h.2
    · exact (((field_info h2 hh hp.le).2.2 p.2).2.2 (le_of_not_gt hm)).2.2
    · have he : raw.psi h p.1 = fun _ => 0 := by funext z; simp [Units.psi, Units.U, hp]
      rw [he, gradient_fun_const]

theorem l6_of (h2 : L2Statement) : L6Statement := by
  intro h C A hh
  let m := raw.mass h
  have hm : 0 < m := (densityIntegrability hh).2.2.1
  obtain ⟨hmeas,hgrad⟩ := field_measurable h2 hh
  refine ⟨hmeas,hgrad,?_⟩
  intro u hu
  have H := field_info h2 hh hu
  have hb (z : R3) := (l4 hh).2.2.2.2.2.2.2.2.1 u z
  have mass : Integrates raw.space (raw.S h u) (max (m-u) 0) := by
    by_cases hz : u = 0
    · subst u
      have hS0 : raw.S h 0 = h := funext fun y => by simp [Units.S]
      rw [hS0, sub_zero, max_eq_left hm.le]
      exact ⟨(densityIntegrability hh).1, rfl⟩
    by_cases he : m ≤ u
    · have hS := funext fun y => ((l4 hh).2.2.2.2.2.1 u he y).2
      rw [hS, max_eq_right (sub_nonpos.mpr he)]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    · have hi : u ∈ Ioo 0 m := ⟨lt_of_le_of_ne hu (Ne.symm hz), lt_of_not_ge he⟩
      have Hm := field_info h2 hh hm.le
      rw [max_eq_left (sub_pos.mpr hi.2).le]
      apply source_mass_of_far (Hm.1.sub H.1) _ (fun z => (hb z).1) (far_difference hh hi)
      intro z
      change raw.S h u z = -S.testLaplacian (raw.U h m - raw.U h u) z / 3
      rw [laplace_sub Hm.1 H.1]
      have e := (Hm.2.2 z).1
      rw [((l4 hh).2.2.2.2.2.1 m le_rfl z).2, sub_zero] at e
      linarith only [e,(H.2.2 z).1]
  have G := (l5_of h2 (H.1.of_le (by norm_num)) H.2.1).1 (k := h-raw.S h u) H.1
    (fun z => by change h z-raw.S h u z = _; linarith only [(H.2.2 z).1])
    ((densityIntegrability hh).1.sub mass.1)
    ⟨C,.of_forall fun z => abs_le.mpr ⟨by change -C ≤ h z-raw.S h u z; linarith [(hh.pos z),(hb z).2],
      by change h z-raw.S h u z ≤ C; linarith [hh.bounded z,(hb z).1]⟩⟩
  refine ⟨H.1,mass,G.1,G.2.1,H.2.1,?_⟩
  intro y
  obtain ⟨hr,hq,hval,hcap⟩ := charge_value hh hu y
  obtain ⟨hp,hi,he⟩ := H.2.2 y
  refine ⟨hr, ?_, hq, hval,hcap,fun hx => ⟨charge_derivative hh hx y,hi hx⟩,he⟩
  change -S.testLaplacian (fun z => (2 / 3 : ℝ) * raw.U h u z) y = 2 * (h y - raw.S h u y)
  rw [laplace_scale H.1]
  linarith only [hp]

theorem l6 : L6Statement := l6_of W.l2

end
end LiebOxford.Blueprint.C0.X

end LO_C0_X_Field_sec
