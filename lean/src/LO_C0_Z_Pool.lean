import LO_C0_Z_Setup
import LO1486_S_Site

/-!
# Consolidated module `LO_C0_Z_Pool`

Combines: `LO_C0_Z_Site`, `LO_C0_Z_Pool`.
-/

section LO_C0_Z_Site_sec

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Gradient
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.BlueprintVerify.StoppingRadiusReduction (ballMass_measurable_prod)
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Z

noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space

private theorem ballMass_deriv_prod (h3 : L3Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) (y : R3) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (fun p : R3 × ℝ => raw.M h p.1 p.2)
      ((innerSL ℝ (raw.V h y t)).coprod (smulRight (1 : ℝ →L[ℝ] ℝ) (raw.P h y t))) (y,t) := by
  let M : R3 × ℝ → ℝ := fun p => raw.M h p.1 p.2
  have hm : DifferentiableAt ℝ M (y,t) :=
    ((h3 hh).2.2.1.contDiffAt ((isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd).mem_nhds ht)).differentiableAt
      (by norm_num)
  let D := fderiv ℝ M (y,t)
  obtain ⟨hr, hy, _⟩ := (h3 hh).2.2.2.2.2.1 y t ht
  have hleft : D.comp (inl ℝ R3 ℝ) = innerSL ℝ (raw.V h y t) := by
    have hpart : HasFDerivAt (fun z => raw.M h z t) (innerSL ℝ (raw.V h y t)) y :=
      hasGradientAt_iff_hasFDerivAt.mp hy
    change HasFDerivAt (M ∘ (fun z : R3 => (z,t))) (innerSL ℝ (raw.V h y t)) y at hpart
    exact (hm.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y t)).unique hpart
  have hright : D.comp (inr ℝ R3 ℝ) = smulRight (1 : ℝ →L[ℝ] ℝ) (raw.P h y t) :=
    (hm.hasFDerivAt.comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) y t)).unique hr.hasFDerivAt
  refine hm.hasFDerivAt.congr_fderiv ?_
  change D = _
  apply ContinuousLinearMap.ext
  intro p
  have he : p = (inl ℝ R3 ℝ) p.1 + (inr ℝ R3 ℝ) p.2 := by simp
  conv_lhs => rw [he, map_add]
  change (D.comp (inl ℝ R3 ℝ)) p.1 + (D.comp (inr ℝ R3 ℝ)) p.2 = _
  rw [hleft, hright]
  rfl

-- The chain rule elaborates both chart-specific derivatives and the Hilbert-space dual.
set_option maxHeartbeats 600000 in
theorem site_gradient (h3 : L3Statement) (h4 : L4Statement) {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) {f : ℝ → ℝ}
    (hf : ∀ u, 0 < u → HasDerivAt (primF f) (f u) u) : SiteGradient h f := by
  intro x y hxy
  let t := ‖x-y‖
  let n := t⁻¹ • (x-y)
  let v := raw.M h y t
  have ht : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hxy' : y-x = -(x-y) := by abel
  have hd : HasFDerivAt (fun z : R3 => ‖x-z‖) (innerSL ℝ (-n)) y := by
    simpa only [hxy', smul_neg, n, t] using S.hasFDerivAt_siteRadius hxy
  have hM : HasFDerivAt (fun z : R3 => raw.M h z ‖x-z‖)
      (innerSL ℝ (raw.V h y t - raw.P h y t • n)) y := by
    refine ((ballMass_deriv_prod h3 hh y ht).comp y ((hasFDerivAt_id y).prodMk hd)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro d
    simp [mul_comm, sub_eq_add_neg]
  have hv : 0 < v := (((h4 hh).1 y).2.1.mapsTo ht).1
  let β := sphereMoment h y t - sphereMean h y t • n
  obtain ⟨_, _, hP, hV, _⟩ := (h3 hh).2.2.2.2.2.1 y t ht
  have hM' : HasFDerivAt (fun z : R3 => raw.M h z ‖x-z‖) (innerSL ℝ ((3*t^2) • β)) y := by
    refine hM.congr_fderiv ?_
    change innerSL ℝ (raw.V h y t - raw.P h y t • n) = _
    rw [hP, hV]
    simp only [β, smul_sub, smul_smul]
  have hF : HasFDerivAt (fun z : R3 => primF f (raw.M h z ‖x-z‖))
      (f v • innerSL ℝ ((3*t^2) • β)) y := by
    have h := (hf v hv).comp_hasFDerivAt y hM'
    exact h
  have hInv : HasFDerivAt (fun z : R3 => ‖x-z‖⁻¹) (-(t^2)⁻¹ • innerSL ℝ (-n)) y :=
    (hasDerivAt_inv ht.ne').comp_hasFDerivAt y hd
  change HasGradientAt (sitePot (raw.dxDensity h) f x)
    ((primF f v/t^2) • n + (3*t*f v) • β) y
  rw [hasGradientAt_iff_hasFDerivAt]
  have hq := hF.mul hInv
  have hq' : HasFDerivAt (sitePot (raw.dxDensity h) f x)
      (primF f v • (-(t^2)⁻¹ • innerSL ℝ (-n)) + t⁻¹ • (f v • innerSL ℝ ((3*t^2) • β))) y := by
    unfold sitePot
    simp only [div_eq_mul_inv]
    exact hq
  refine hq'.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro d
  change (_ : ℝ) = (innerSL ℝ ((primF f v/t^2) • n+(3*t*f v) • β)) d
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left, inner_neg_left]
  field_simp [ht.ne']


theorem site_interval {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (h3 : L3Statement) {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ u → primF f u ∈ Icc 0 1) (x y : R3) :
    sitePot (raw.dxDensity h) f x y ∈ Icc 0 ‖x-y‖⁻¹ := by
  let d := ‖x-y‖
  have hM := ((h3 hh).2.2.2.2.2.2.1 d (norm_nonneg _) ).2.2 y
  obtain ⟨hn, hle⟩ := hf (raw.M h y d) hM.1
  exact ⟨div_nonneg hn (norm_nonneg _), by
    change primF f (raw.M h y d)/d ≤ d⁻¹
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) hle⟩

private theorem cutoff_pole_strip {h : R3 → ℝ} {C A : ℝ}
    (hh : PositiveDensity h C A) (h3 : L3Statement) (j : ℕ) {x y : R3}
    (hxy : ‖x-y‖ < (1/(((j:ℝ)+4)*C))^(1/3 : ℝ)) :
    sitePot (raw.dxDensity h) (S.bulkCutoffLaw j).f x y = 0 := by
  let d := ‖x-y‖
  have hpos : 0 < ((j:ℝ)+4)*C := mul_pos (by positivity) hh.cap_pos
  have hd := pow_lt_pow_left₀ hxy (norm_nonneg _) (by norm_num : 3 ≠ 0)
  rw [OneSided.C.rpow_third_cube (div_nonneg (by norm_num) hpos.le)] at hd
  have hM := ((h3 hh).2.2.2.2.2.2.1 d (norm_nonneg _)).2.2 y
  have hMc : raw.M h y d < (S.bulkCutoffLaw j).δ := by
    change raw.M h y d < ((j:ℝ)+4)⁻¹
    calc
      _ ≤ C*d^3 := hM.2.trans (min_le_left _ _)
      _ < C * (1/(((j:ℝ)+4)*C)) := mul_lt_mul_of_pos_left hd hh.cap_pos
      _ = _ := by field_simp [hh.cap_pos.ne', show ((j:ℝ)+4) ≠ 0 by positivity]
  change primF (S.bulkCutoffLaw j).f (raw.M h y d)/d = 0
  rw [S.primF_eq_zero_of_lt_cutoff _ hM.1 hMc, zero_div]

theorem cutoff_site_regular {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (h3 : L3Statement) (h4 : L4Statement) (j : ℕ) :
    let f := (S.bulkCutoffLaw j).f
    ContDiff ℝ 2 (fun p : R3 × R3 => sitePot (raw.dxDensity h) f p.1 p.2) ∧ SiteGradient h f ∧
    ∀ x y, sitePot (raw.dxDensity h) f x y ∈ Icc 0 ‖x-y‖⁻¹ ∧
      (‖x-y‖ < (1/(((j:ℝ)+4)*C))^(1/3 : ℝ) → sitePot (raw.dxDensity h) f x y = 0) := by
  let L := S.bulkCutoffLaw j
  refine ⟨?_, site_gradient h3 h4 hh (fun u _ => S.primF_hasDerivAt L.smooth.continuous u),
    fun x y => ⟨site_interval hh h3 (fun _ => S.primF_mem_Icc L) x y, cutoff_pole_strip hh h3 j⟩⟩
  rw [contDiff_iff_contDiffAt]
  intro p
  let d := fun q : R3 × R3 => q.1-q.2
  have hd : ContDiff ℝ 2 d := contDiff_fst.sub contDiff_snd
  by_cases hp : d p = 0
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    have hR : 0 < (1/(((j:ℝ)+4)*C))^(1/3 : ℝ) := by have := hh.cap_pos; positivity
    have hnear : ∀ᶠ q in 𝓝 p, ‖d q‖ < (1/(((j:ℝ)+4)*C))^(1/3 : ℝ) :=
      ((hd.continuous.norm).continuousAt).eventually (Iio_mem_nhds (by simpa [hp] using hR))
    exact hnear.mono fun _ hq => cutoff_pole_strip hh h3 j hq
  · have hdnorm : ContDiffAt ℝ 2 (fun q => ‖d q‖) p := hd.contDiffAt.norm ℝ hp
    have hpos : 0 < ‖d p‖ := norm_pos_iff.mpr hp
    have hm : ContDiffAt ℝ 2 (fun q : R3 × ℝ => raw.M h q.1 q.2) (p.2, ‖d p‖) :=
      (((h3 hh).2.2.1).of_le (by norm_num)).contDiffAt
        ((isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd).mem_nhds hpos)
    have harg : ContDiffAt ℝ 2 (fun q => (q.2, ‖d q‖)) p := contDiff_snd.contDiffAt.prodMk hdnorm
    have hcomp1 := hm.comp p harg
    have hcomp2 := (S.primF_contDiff L).contDiffAt.comp p hcomp1
    exact (hcomp2.div hdnorm hpos.ne').congr_of_eventuallyEq (.of_forall fun _ => rfl)

theorem site_measurable {h : R3 → ℝ} (hh : Continuous h) {f : ℝ → ℝ} (hf : Integrable f volume) :
    Measurable (fun p : R3 × R3 => sitePot (raw.dxDensity h) f p.1 p.2) := by
  have hM := ballMass_measurable_prod (g := raw.dxDensity h)
    (hh.measurable.const_mul (c ^ 3))
  have hF : Continuous (primF f) :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0
  unfold sitePot
  exact (hF.measurable.comp (hM.comp (measurable_snd.prodMk
    ((measurable_fst.sub measurable_snd).norm)))).div ((measurable_fst.sub measurable_snd).norm)

end

end LiebOxford.Blueprint.C0.Z

end LO_C0_Z_Site_sec

section LO_C0_Z_Pool_sec

open MeasureTheory Set
open scoped Gradient
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.BlueprintVerify.StoppingRadiusReduction (ballMass_measurable_prod)
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Z

noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space
local notation "du" => volume.restrict (Ioo (0 : ℝ) 1)

theorem pool_admissible {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (hm : 0 ≤ raw.mass h) (h4 : L4Statement) (h6 : L6Statement) :
    let m := raw.mass h
    let b := raw.pool h
    Measurable b ∧ AdmissibleBg (raw.dxDensity b) ∧ (∀ y, b y ∈ Icc 0 C) ∧
      (∀ y, Integrable (fun u => bulkLaw u * raw.S h u y) du) ∧
      Integrable (fun p : ℝ × R3 => bulkLaw p.1 * raw.S h p.1 p.2) ((du).prod ν) ∧
      Integrable (fun u => bulkLaw u * max (m-u) 0) du ∧
      Integrates ν (fun y => |b y|) (∫ u, bulkLaw u * max (m-u) 0 ∂du) ∧ oneNorm ν b ≤ m := by
  dsimp only
  have : SFinite ν := by unfold Units.space; infer_instance
  let b := raw.pool h
  let m := raw.mass h
  let g := fun p : ℝ × R3 => bulkLaw p.1 * raw.S h p.1 p.2
  have hs := (h4 hh).2.2.2.2.2.2.2
  have hsm := hs.1
  have hSb := hs.2.1
  have hgm : Measurable g := (S.bulkLaw_measurable.comp measurable_fst).mul hsm
  have hbm : Measurable b := hgm.stronglyMeasurable.integral_prod_left'.measurable
  have hgn (p : ℝ × R3) : 0 ≤ g p :=
    mul_nonneg (S.bulkLaw_nonneg _) (hSb _ _).1
  have hfi (y : R3) : Integrable (fun u => g (u,y)) du := by
    refine (S.bulkLaw_integrable.integrableOn.const_mul C).mono'
      (hgm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    change ‖g (u,y)‖ ≤ C*bulkLaw u
    rw [Real.norm_of_nonneg (hgn (u,y)), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hSb u y).2 (S.bulkLaw_nonneg u)
  have hLawMass : (∫ u, bulkLaw u ∂du) = 1 := by
    rw [show (∫ u, bulkLaw u ∂du) = ∫ u in (0:ℝ)..1, bulkLaw u from integral_Ioo_as_interval zero_le_one]
    exact OneSided.C.primF_bulk_of_ge_one le_rfl
  have hbBound (y : R3) : b y ∈ Icc 0 C := by
    refine ⟨integral_nonneg (fun u => hgn (u,y)), ?_⟩
    have h := integral_mono (hfi y) (S.bulkLaw_integrable.integrableOn.const_mul C) fun u => by
      change g (u,y) ≤ C*bulkLaw u
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hSb u y).2 (S.bulkLaw_nonneg u)
    change b y ≤ C at ⊢
    rw [integral_const_mul, hLawMass, mul_one] at h
    exact h
  have hmi : Integrable (fun u => bulkLaw u * max (m-u) 0) du := by
    refine (S.bulkLaw_integrable.integrableOn.const_mul m).mono'
      (S.bulkLaw_measurable.mul (((measurable_const (a := m)).sub measurable_id).max (measurable_const (a := (0 : ℝ))))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (S.bulkLaw_nonneg u) (le_max_right _ _)), mul_comm m (bulkLaw u)]
    exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ hu.1.le) hm) (S.bulkLaw_nonneg _)
  have hgi : Integrable g ((du).prod ν) := by
    refine (integrable_prod_iff hgm.aestronglyMeasurable).mpr ⟨?_, hmi.congr ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact ((h6 hh).2.2 u hu.1.le).2.1.1.const_mul (bulkLaw u)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have he : (fun y => ‖g (u,y)‖) = fun y => bulkLaw u * raw.S h u y := by
        funext y
        exact Real.norm_of_nonneg (hgn (u,y))
      rw [he, integral_const_mul, (((h6 hh).2.2 u hu.1.le).2.1).2]
  have hbi : Integrable b ν := hgi.integral_prod_right
  have hBabs : (fun y => |b y|) = b := funext fun y => abs_of_nonneg (hbBound y).1
  have hval : (∫ y, b y ∂ν) = ∫ u, bulkLaw u * max (m-u) 0 ∂du := by
    change (∫ y, (∫ u, g (u,y) ∂du) ∂ν) = _
    rw [← integral_prod_symm _ hgi, integral_prod _ hgi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    change (∫ y, bulkLaw u * raw.S h u y ∂ν) = _
    rw [integral_const_mul, (((h6 hh).2.2 u hu.1.le).2.1).2]
  refine ⟨hbm, raw_admissible hbi hbBound, hbBound, hfi, hgi, hmi, ⟨hBabs ▸ hbi, hBabs ▸ hval⟩, ?_⟩
  unfold oneNorm
  rw [hBabs, hval]
  calc
    _ ≤ ∫ u, m * bulkLaw u ∂du := by
      refine integral_mono_ae hmi (S.bulkLaw_integrable.integrableOn.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [mul_comm m]
      exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ hu.1.le) hm) (S.bulkLaw_nonneg _)
    _ = _ := by rw [integral_const_mul, hLawMass, mul_one]

private theorem q_nonneg {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (h4 : L4Statement) {u : ℝ} (hu : u ∈ Ioo 0 (raw.mass h)) (y : R3) :
    0 ≤ raw.q h u y :=
  by rw [Units.q, ite_eq_left hu]; exact inv_nonneg.mpr (((h4 hh).2.2.1 u hu y).2.2.2.1.le)

theorem sorted_Q {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (hden : DensityIntegrabilityStatement) (h3 : L3Statement) (h4 : L4Statement)
    (h4sub : L4SubstitutionStatement) (h6 : L6Statement) (y : R3) :
    let m := raw.mass h
    Integrable (fun x => h x * (‖x-y‖⁻¹ - sitePot (raw.dxDensity h) bulkLaw x y)) ν ∧
      IntegrableOn (fun s => (1-primF bulkLaw s)*raw.q h s y) (Ioo 0 m) ∧
      raw.Q h y = ∫ s in Ioo 0 m, (1-primF bulkLaw s)*raw.q h s y := by
  dsimp only
  let m := raw.mass h
  let f := fun x => h x * (‖x-y‖⁻¹ - sitePot (raw.dxDensity h) bulkLaw x y)
  let F := primF bulkLaw
  have hmass : 0 < m := (hden hh).2.2.1
  have hhAdm := raw_admissible (hden hh).1 (fun z => ⟨(hh.pos z).le, hh.bounded z⟩)
  have hi : Integrable f ν := by
    have hpair : Measurable (fun x : R3 => (x, y)) :=
      measurable_id.prodMk measurable_const
    have hm := (site_measurable hh.smooth.continuous S.bulkLaw_integrable).comp hpair
    have hkernel : Measurable (fun x : R3 => ‖x-y‖⁻¹) :=
      (by fun_prop : Continuous fun x : R3 => ‖x - y‖).measurable.inv
    have himaj := raw_pot_integrable hhAdm y
    refine himaj.mono' (hh.smooth.continuous.measurable.mul (hkernel.sub hm)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have b := site_interval hh h3 (fun _ hu => OneSided.C.primF_bulk_bounds hu) x y
    change ‖h x * (‖x-y‖⁻¹ - sitePot (raw.dxDensity h) bulkLaw x y)‖ ≤ h x * ‖y-x‖⁻¹
    rw [Real.norm_of_nonneg (mul_nonneg (hh.pos x).le (sub_nonneg.mpr b.2)), norm_sub_rev y x]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ b.1) (hh.pos x).le
  have hq : IntegrableOn (fun s => raw.q h s y) (Ioo 0 m) := by
    simpa only [m, min_self] using (((h6 hh).2.2 m hmass.le).2.2.2.2.2 y).2.2.1
  have hM := ballMass_measurable_prod (g := raw.dxDensity h)
    (hh.smooth.continuous.measurable.const_mul (c ^ 3))
  have hF : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ => S.bulkLaw_integrable.intervalIntegrable) 0
  let θ := fun p : R3 × ℝ => (1-F (raw.M h p.1 p.2))/p.2
  have hθ : Measurable θ :=
    ((measurable_const (a := (1 : ℝ))).sub (hF.measurable.comp hM)).div measurable_snd
  have hconv (s : ℝ) (hs : s ∈ Ioo 0 m) :
      θ (y,raw.r h s y) = (1-F s)*raw.q h s y := by
    have hr := (h4 hh).2.2.1 s hs y
    change (1-F (raw.M h y (raw.r h s y)))/raw.r h s y = _
    rw [hr.2.2.2.2.1, Units.q, ite_eq_left hs, div_eq_mul_inv]
  have hqi : IntegrableOn (fun s => (1-F s)*raw.q h s y) (Ioo 0 m) := by
    have hpair2 : Measurable (fun s : ℝ => (s, y)) := measurable_id.prodMk measurable_const
    have hqm := ((h4 hh).2.2.2.2.2.2.1).comp hpair2
    refine hq.mono' (((measurable_const (a := (1 : ℝ))).sub hF.measurable).mul hqm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hF := OneSided.C.primF_bulk_bounds hs.1.le
    have hq0 := q_nonneg hh h4 hs y
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hF.2) hq0)]
    exact mul_le_of_le_one_left hq0 (sub_le_self _ hF.1)
  have hsub := (h4sub hh).2 θ
    (hθ.indicator (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioi))
  have hpull : IntegrableOn (fun s => θ (y,raw.r h s y)) (Ioo 0 m) :=
    hqi.congr_fun (fun s hs => (hconv s hs).symm) measurableSet_Ioo
  have he := (hsub.1 y).2 ((hsub.1 y).1.mpr hpull)
  refine ⟨hi, hqi, ?_⟩
  change (∫ x, f x ∂ν) = _
  rw [raw_polar hi y]
  calc
    _ = ∫ t in Ioi (0:ℝ), θ (y,t) * raw.P h y t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := ht
      have hf : (fun ω : Metric.sphere (0:R3) 1 => f (y+t • (ω:R3))) =
          fun ω : Metric.sphere (0:R3) 1 => θ (y,t) * h (y+t • (ω:R3)) := by
        funext ω
        have hd : ‖(y+t • (ω:R3))-y‖ = t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le,
            norm_eq_of_mem_sphere ω, mul_one]
        dsimp [f, θ, sitePot, F, Units.M]
        rw [hd, div_eq_mul_inv, div_eq_mul_inv]
        ring
      dsimp only
      rw [hf, integral_const_mul, ((h3 hh).2.2.2.2.2.1 y t ht0).2.2.1]
      unfold sphereMean
      ring
    _ = ∫ s in Ioo 0 m, θ (y,raw.r h s y) := he
    _ = _ := setIntegral_congr_fun measurableSet_Ioo hconv


private theorem bulk_tail {s : ℝ} (hs : 0 < s) :
    (∫ u, (Ioi s).indicator bulkLaw u ∂du) = 1-primF bulkLaw s := by
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    show Ioi s ∩ Ioo (0:ℝ) 1 = Ioo s 1 by
      ext u
      exact ⟨fun hu => ⟨hu.1, hu.2.2⟩, fun hu => ⟨hu.1, hs.trans hu.1, hu.2⟩⟩]
  by_cases hs1 : s ≤ 1
  · rw [integral_Ioo_as_interval hs1]
    have h := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := s) (c := 1)
      S.bulkLaw_integrable.intervalIntegrable S.bulkLaw_integrable.intervalIntegrable
    change primF bulkLaw s + (∫ u in s..1, bulkLaw u) = primF bulkLaw 1 at h
    rw [OneSided.C.primF_bulk_of_ge_one le_rfl] at h
    linarith
  · rw [Ioo_eq_empty (not_lt.mpr (le_of_not_ge hs1)), setIntegral_empty,
      OneSided.C.primF_bulk_of_ge_one (le_of_not_ge hs1), sub_self]

private theorem Q_sorted_to_mixture {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (hm : 0 < raw.mass h) (h4 : L4Statement) (h6 : L6Statement) (y : R3) :
    Integrates du (fun u => bulkLaw u * raw.psi h u y)
      ((2/3) * ∫ s in Ioo 0 (raw.mass h), (1-primF bulkLaw s)*raw.q h s y) := by
  let m := raw.mass h
  let ds := volume.restrict (Ioo 0 m)
  let q := fun s => raw.q h s y
  let G := fun p : ℝ × ℝ => if p.2 < p.1 then bulkLaw p.1 * q p.2 else 0
  have hs := (h6 hh).2.2
  have hqi : Integrable q ds := by
    simpa only [IntegrableOn, q, ds, m, min_self] using ((hs m hm.le).2.2.2.2.2 y).2.2.1
  have hqm : Measurable q :=
    ((h4 hh).2.2.2.2.2.2.1).comp (measurable_id.prodMk measurable_const)
  have hGm : Measurable G := Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    ((S.bulkLaw_measurable.comp measurable_fst).mul (hqm.comp measurable_snd)) measurable_const
  have hGi : Integrable G ((du).prod ds) := by
    refine (S.bulkLaw_integrable.integrableOn.mul_prod hqi).mono hGm.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    dsimp [G]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have hleft {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
      bulkLaw u * raw.psi h u y = (2/3) * ∫ s, G (u,s) ∂ds := by
    have hc : Iio u ∩ Ioo 0 m = Ioo 0 (min u m) := by
      ext s
      rw [mem_inter_iff, mem_Iio, mem_Ioo, mem_Ioo, lt_min_iff]
      tauto
    change _ = (2/3) * ∫ s, (Iio u).indicator (fun s => bulkLaw u*q s) s ∂ds
    rw [integral_indicator measurableSet_Iio]
    dsimp only [ds]
    rw [Measure.restrict_restrict measurableSet_Iio, hc,
      integral_const_mul, ((hs u hu.1.le).2.2.2.2.2 y).2.2.2.1]
    ring
  have hright {s : ℝ} (hs : s ∈ Ioo 0 m) :
      (∫ u, G (u,s) ∂du) = (1-primF bulkLaw s)*q s := by
    have he : (fun u => G (u,s)) = fun u => (Ioi s).indicator bulkLaw u * q s := by
      funext u
      by_cases h : u ∈ Ioi s
      · rw [indicator_of_mem h]
        exact ite_eq_left h
      · rw [indicator_of_notMem h, zero_mul]
        exact ite_eq_right h
    rw [he, integral_mul_const, bulk_tail hs.1]
  have hprodVal : (∫ p, G p ∂((du).prod ds)) = ∫ s, (1-primF bulkLaw s)*q s ∂ds := by
    rw [integral_prod_symm _ hGi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hright hs
  refine ⟨(hGi.integral_prod_left.const_mul (2/3)).congr ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (hleft hu).symm
  · rw [← hprodVal, integral_prod _ hGi, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hleft hu

theorem pooled_Q {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (hden : DensityIntegrabilityStatement) (h3 : L3Statement) (h4 : L4Statement)
    (h4sub : L4SubstitutionStatement) (h6 : L6Statement) (y : R3) :
    let m := raw.mass h
    let b := raw.pool h
    let w := sitePot (raw.dxDensity h)
    Integrable (fun x => h x * (‖x-y‖⁻¹ - w bulkLaw x y)) ν ∧
      IntegrableOn (fun s => (1-primF bulkLaw s) * raw.q h s y) (Ioo 0 m) ∧
      Integrable (fun u => bulkLaw u * raw.psi h u y) du ∧
      Integrable (fun x => (h x - b x) * ‖y-x‖⁻¹) ν ∧
      raw.Q h y = (∫ s in Ioo 0 m, (1-primF bulkLaw s) * raw.q h s y) ∧
      raw.Q h y = (3/2) * (∫ u, bulkLaw u * raw.psi h u y ∂du) ∧ raw.Q h y = raw.pot (h-b) y := by
  dsimp only
  have : SFinite ν := by unfold Units.space; infer_instance
  let b := raw.pool h
  let m := raw.mass h
  let g := fun x : R3 => ‖y-x‖⁻¹
  have hm : 0 < m := (hden hh).2.2.1
  obtain ⟨hbMeas, hbAdm, _, hSlice, _, _⟩ := pool_admissible hh hm.le h4 h6
  have hhAdm := raw_admissible (hden hh).1 (fun z => ⟨(hh.pos z).le, hh.bounded z⟩)
  obtain ⟨hQi, hqInt, hQ⟩ := sorted_Q hh hden h3 h4 h4sub h6 y
  obtain ⟨hPi, hPval⟩ := Q_sorted_to_mixture hh hm h4 h6 y
  have hQi₂ : raw.Q h y = (3/2)*(∫ u, bulkLaw u*raw.psi h u y ∂du) := by
    rw [hPval, hQ]
    ring
  have hhi := raw_pot_integrable hhAdm y
  have hbi := raw_pot_integrable hbAdm y
  have hdiff : Integrable (fun x => (h x-b x)*g x) ν := by
    refine (hhi.sub hbi).congr (ae_of_all _ fun x => ?_)
    dsimp [g, b]
    ring
  let F := fun p : ℝ × R3 => bulkLaw p.1*(raw.S h p.1 p.2 * g p.2)
  have hsm := (h4 hh).2.2.2.2.2.2.2.1
  have hsbound := (h4 hh).2.2.2.2.2.2.2.2.1
  have hgm : Measurable g := (by fun_prop : Continuous fun x : R3 => ‖y - x‖).measurable.inv
  have hFm : Measurable F := (S.bulkLaw_measurable.comp measurable_fst).mul
    (hsm.mul (hgm.comp measurable_snd))
  have hFcol (x : R3) : (∫ u, F (u,x) ∂du) = b x*g x := by
    change (∫ u, bulkLaw u * (raw.S h u x*g x) ∂du) = _
    simp_rw [← mul_assoc, integral_mul_const]
    rfl
  have hFint : Integrable F ((du).prod ν) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).mpr ⟨?_, hbi.congr ?_⟩
    · exact ae_of_all _ fun x => by
        simpa only [F, mul_assoc] using (hSlice x).mul_const (g x)
    · exact ae_of_all _ fun x => by
        have he : (fun u => ‖F (u,x)‖) = fun u => F (u,x) := by
          funext u
          exact Real.norm_of_nonneg (mul_nonneg (S.bulkLaw_nonneg _)
            (mul_nonneg (hsbound _ _).1 (inv_nonneg.mpr (norm_nonneg _))))
        dsimp only
        rw [he, hFcol]
  have hFval : (∫ u, ∫ x, F (u,x) ∂ν ∂du) = ∫ x, b x * g x ∂ν := by
    rw [← integral_prod _ hFint, integral_prod_symm _ hFint]
    exact integral_congr_ae (ae_of_all _ hFcol)
  have hpt (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      (3/2)*bulkLaw u*raw.psi h u y =
        bulkLaw u*(∫ x, h x*g x ∂ν) - ∫ x, F (u,x) ∂ν := by
    have hu6 := (h6 hh).2.2 u hu.1.le
    have hSi : Integrable (fun x => raw.S h u x*g x) ν :=
      raw_pot_integrable (raw_admissible hu6.2.1.1 (hsbound u)) y
    have hq : raw.U h u y = (∫ x, h x*g x ∂ν) - ∫ x, raw.S h u x*g x ∂ν := by
      rw [show raw.U h u y = raw.pot (h-raw.S h u) y from congr_fun hu6.2.2.2.1 y, raw_pot_eq,
        ← integral_sub hhi hSi]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by dsimp [g]; ring
    rw [Units.psi, hq, show (∫ x, F (u,x) ∂ν) = bulkLaw u * ∫ x, raw.S h u x*g x ∂ν
      by dsimp only [F]; exact integral_const_mul _ _]
    ring
  have hLaw : (∫ u, bulkLaw u ∂du) = 1 := by
    rw [show (∫ u, bulkLaw u ∂du) = ∫ u in (0:ℝ)..1, bulkLaw u from integral_Ioo_as_interval zero_le_one]
    exact OneSided.C.primF_bulk_of_ge_one le_rfl
  have hpot : raw.Q h y = raw.pot (h-b) y := by
    rw [hQi₂, ← integral_const_mul, raw_pot_eq]
    have he : (∫ u, (3/2 : ℝ)*(bulkLaw u * raw.psi h u y) ∂du) =
        ∫ u, bulkLaw u*(∫ x, h x*g x ∂ν) - (∫ x, F (u,x) ∂ν) ∂du := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [← mul_assoc]
      exact hpt u hu
    rw [he, integral_sub (S.bulkLaw_integrable.integrableOn.mul_const _) hFint.integral_prod_left,
      integral_mul_const, hLaw, one_mul, hFval, ← integral_sub hhi hbi]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [g]; ring
  exact ⟨hQi, hqInt, hPi, hdiff, hQ, hQi₂, hpot⟩

end

end LiebOxford.Blueprint.C0.Z

end LO_C0_Z_Pool_sec
