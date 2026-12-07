import LO_T2_A_ReservesCert
import LO_C0_Z_Deficit
import LO_C0_Z_Setup
import LO_C0_X_Ball
import LO_C0_X_Stopping
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Strengthened Variance Comparison and Stability Terms (`T2L2Statement`)

Proves `reserves_of` from the concavity prefix certificate `l2Certificate` and Cluster Y
(`L7`, `L9`, `L11c`, `L12`, `L17`), delivering the strengthened variance bound at `α = 199 / 200`
and both stability terms `𝒟₁` (`λ₁ = 1 / 20000`) and `𝒟₂` (`λ₂ = 99 / 20000`).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Gradient
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

namespace LiebOxford.Blueprint.T2.A

noncomputable section

local notation "ν" => Units.raw.space
local notation "du" => (volume.restrict (Ioo (0 : ℝ) 1))
local notation "ds" => (volume.restrict (Ioi (0 : ℝ)))

private theorem layer_interval_alpha {a w : ℝ → ℝ}
    (ha : Integrable a du) (hw : AntitoneOn w (Ioc 0 1)) (s : ℝ)
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, a t = (t2Alpha * W t - K T t) * t ^ (2 / 3 : ℝ)) :
    let levels := {t ∈ Ioo (0 : ℝ) 1 | s < w t}
    let domain := insert 0 levels
    domain.Nonempty ∧ BddAbove domain ∧ sSup domain ∈ Icc 0 1 ∧
      Integrates (volume.restrict levels) a (strengthenedPrefix ((sSup domain) ^ (1 / 3 : ℝ))) := by
  dsimp only
  let levels := {t ∈ Ioo (0 : ℝ) 1 | s < w t}
  let domain := insert 0 levels
  let l := sSup domain
  have h0 : (0 : ℝ) ∈ domain := mem_insert _ _
  have hne : domain.Nonempty := ⟨0, h0⟩
  have hba : BddAbove domain := ⟨1, fun t ht => by
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact zero_le_one
    · exact ht.1.2.le⟩
  have hl : l ∈ Icc 0 1 := ⟨le_csSup hba h0, csSup_le hne fun t ht => by
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact zero_le_one
    · exact ht.1.2.le⟩
  have hin : Ioo 0 l ⊆ levels := by
    intro t ht
    have hti : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hl.2⟩
    obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup hne ht.2
    rcases mem_insert_iff.mp hy with rfl | hy
    · exact (ht.1.not_gt hty).elim
    · exact ⟨hti, hy.2.trans_le (hw ⟨hti.1, hti.2.le⟩ ⟨hy.1.1, hy.1.2.le⟩ hty.le)⟩
  have hout : levels ⊆ Ioc 0 l := fun _ ht =>
    ⟨ht.1.1, le_csSup hba (mem_insert_of_mem 0 ht)⟩
  have hae : levels =ᵐ[(volume : Measure ℝ)] Ioo 0 l := by
    have hnot : ∀ᵐ t : ℝ ∂volume, t ≠ l := by rw [ae_iff]; simp
    filter_upwards [hnot] with t ht
    exact ⟨fun h => ⟨(hout h).1, (hout h).2.lt_of_ne ht⟩, fun h => hin h⟩
  refine ⟨hne, hba, hl, ?_, ?_⟩
  · exact (show IntegrableOn a (Ioo (0 : ℝ) 1) volume from ha).mono_set fun _ ht => ht.1
  · rw [strengthenedPrefix, OneSided.C.rpow_third_cube hl.1, setIntegral_congr_set hae]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => he t ⟨ht.1, ht.2.trans_le hl.2⟩

private theorem reserves_abel_and_r1 (h9 : L9Statement) (h11c : L11cStatement)
    (h12 : L12Statement) (h17 : L17Statement) (hcert : T2L2CertificateStatement)
    {h : R3 → ℝ} {cap decay : ℝ} (hh : PositiveDensity h cap decay) :
    (reserveOne h = t2LambdaOne * ((9 / 10) * raw.power h - (3 / 2) * ∫ u, bulkTerm h u ∂du)) ∧
    (variance (raw.Z h) ≤ t2Alpha * ∫ t, W t * raw.v h t ∂du) ∧
    Integrable (fun t => K T t * ‖raw.GZ h t‖ ^ 2) du ∧
    Integrable (fun t => K T t * raw.v h t) du ∧
    Integrable (fun t => W t * raw.v h t) du ∧
    Integrable (fun t => (t2Alpha * W t + K T t) * raw.v h t) du ∧
    Integrable (fun t => (t2Alpha * W t - K T t) * raw.v h t) du ∧
    (variance (raw.Z h) ≤ ∫ t, K T t * raw.v h t ∂du) ∧
    ((∫ t, K T t * raw.v h t ∂du) ≤ t2Alpha * ∫ t, W t * raw.v h t ∂du) ∧
    Integrable (fun u => (bulkLaw u + bulkLaw u ^ 2) * eulerDeficit h u) du ∧
    0 ≤ reserveOne h := by
  obtain ⟨_, hbulkInt, hwv, _, hweighted, _, hWcont, _, _, _⟩ := Z.l16_of h9 h11c hh
  obtain ⟨hvCont, hvBounds, _, hvLower, _, hvAnti, _⟩ := h11c hh
  obtain ⟨hTc, hTd, _, _, _, hKcont, _, _, hKb⟩ := Z.coordinateCert
  obtain ⟨_, _, hpref0, hpref_pos, _⟩ := hcert
  have hvm := Z.v_measurable hvCont
  have hv (t : ℝ) : 0 ≤ raw.v h t := Z.v_nonneg (fun s hs => (hvBounds s hs).2) t
  have hKm : Measurable (K T) := by
    have heq : K T = (Ioo (0 : ℝ) 1).piecewise (K T) 0 := by
      funext t
      by_cases ht' : t ∈ Ioo (0 : ℝ) 1
      · rw [piecewise_eq_of_mem _ _ _ ht']
      · rw [piecewise_eq_of_notMem _ _ _ ht', K, ite_eq_right ht']; rfl
    rw [heq]
    exact (hKcont.mono Ioo_subset_Icc_self).measurable_piecewise continuousOn_const measurableSet_Ioo
  have hkb {t : ℝ} (ht' : t ∈ Ioo (0 : ℝ) 1) :
      K T t ∈ Icc 0 (18 * coordMean T * t ^ (1 / 3 : ℝ)) := by
    obtain ⟨h₁, h₂⟩ := hKb t (Ioo_subset_Icc_self ht')
    exact ⟨h₁.1, h₁.2.trans h₂⟩
  have hkv : Integrable (fun t => K T t * raw.v h t) du := by
    refine (hweighted.const_mul (18 * coordMean T)).mono' (hKm.mul hvm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
    change ‖K T t * raw.v h t‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hkb ht').1 (hv t))]
    exact (mul_le_mul_of_nonneg_right (hkb ht').2 (hv t)).trans_eq (mul_assoc _ _ _)
  have hp := (h12 hh).1
  have hele {t : ℝ} (ht' : t ∈ Ioo (0 : ℝ) 1) :
      0 ≤ K T t * ‖raw.GZ h t‖ ^ 2 ∧ K T t * ‖raw.GZ h t‖ ^ 2 ≤ K T t * raw.v h t := by
    have hG : raw.GZ h t = deriv (raw.Z h) t := ite_eq_left ht'.1
    exact ⟨mul_nonneg (hkb ht').1 (sq_nonneg _),
      mul_le_mul_of_nonneg_left (by rw [hG]; exact (hvLower t ⟨ht'.1, ht'.2.le⟩).1) (hkb ht').1⟩
  have hei : Integrable (fun t => K T t * ‖raw.GZ h t‖ ^ 2) du := by
    refine hkv.mono' ?_ ?_
    · exact (hKm.aemeasurable.mul
        (hp.2.1.aestronglyMeasurable.norm.aemeasurable.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
      rw [Real.norm_of_nonneg (hele ht').1]
      exact (hele ht').2
  have hvar_le_e : variance (raw.Z h) ≤ ∫ t, K T t * ‖raw.GZ h t‖ ^ 2 ∂du :=
    (h17 raw.Field (raw.Z h) (raw.GZ h) hp T hTc
      (fun t ht' => (by norm_num : (0 : ℝ) < 1 / 12).trans_le (hTd t (Ioo_subset_Icc_self ht')))).2.2 hei
  have he_le_kv : (∫ t, K T t * ‖raw.GZ h t‖ ^ 2 ∂du) ≤ ∫ t, K T t * raw.v h t ∂du := by
    apply integral_mono_ae hei hkv
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
    exact (hele ht').2
  have hplus : Integrable (fun t => (t2Alpha * W t + K T t) * raw.v h t) du := by
    refine ((hwv.const_mul t2Alpha).add hkv).congr (ae_of_all _ fun t => by dsimp only [Pi.add_apply]; ring)
  have hminus : Integrable (fun t => (t2Alpha * W t - K T t) * raw.v h t) du := by
    refine ((hwv.const_mul t2Alpha).sub hkv).congr (ae_of_all _ fun t => by dsimp only [Pi.sub_apply]; ring)
  have hkv_le_alpha : (∫ t, K T t * raw.v h t ∂du) ≤ t2Alpha * ∫ t, W t * raw.v h t ∂du := by
    let a := fun t : ℝ => (t2Alpha * W t - K T t) * t ^ (2 / 3 : ℝ)
    let weight := fun t : ℝ => raw.v h t / t ^ (2 / 3 : ℝ)
    let levels := fun s : ℝ => {t ∈ Ioo (0 : ℝ) 1 | s < weight t}
    let sliced := fun p : ℝ × ℝ => if p.1 < weight p.2 then a p.2 else 0
    have ham : Measurable a :=
      ((measurable_const.mul Z.W_continuous.measurable).sub hKm).mul (measurable_id.pow_const (2 / 3 : ℝ))
    have hwm : Measurable weight := hvm.div (measurable_id.pow_const (2 / 3 : ℝ))
    have ha : Integrable a du := by
      have haC : ContinuousOn a (Icc 0 1) :=
        ((continuousOn_const.mul hWcont).sub hKcont).mul
          (Real.continuous_rpow_const (by norm_num)).continuousOn
      exact haC.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hwt (t : ℝ) : 0 ≤ weight t := by
      by_cases ht' : 0 ≤ t
      · exact div_nonneg (hv t) (Real.rpow_nonneg ht' _)
      · have hvz : raw.v h t = 0 := ite_eq_right fun hm => ht' hm.1.le
        simp [weight, hvz]
    have haeq {t : ℝ} (ht' : 0 < t) : a t * weight t = (t2Alpha * W t - K T t) * raw.v h t := by
      dsimp [a, weight]
      have hp := Real.rpow_pos_of_pos ht' (2 / 3 : ℝ)
      field_simp [hp.ne']
    have habs : Integrable (fun t => |a t| * weight t) du := by
      refine hminus.norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
      rw [Real.norm_eq_abs, ← haeq ht'.1, abs_mul, abs_of_nonneg (hwt t)]
    have hsmeas : Measurable sliced :=
      Measurable.ite (measurableSet_lt measurable_fst (hwm.comp measurable_snd))
        (ham.comp measurable_snd) measurable_const
    have hsleft (t : ℝ) : Integrates ds (fun s => sliced (s, t)) (a t * weight t) := by
      have heq : (Iio (weight t)) ∩ Ioi (0 : ℝ) = Ioo 0 (weight t) := by ext s; exact and_comm
      change Integrates ds ((Iio (weight t)).indicator (fun _ => a t)) _
      refine ⟨?_, ?_⟩
      · rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn,
          Measure.restrict_restrict measurableSet_Iio, heq]
        exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      · rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          heq, setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (hwt t), smul_eq_mul, mul_comm]
    have hsint : Integrable sliced (Measure.prod ds du) := by
      refine (integrable_prod_iff' hsmeas.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun t => (hsleft t).1, habs.congr (ae_of_all _ fun t => ?_)⟩
      have heq : (fun s => ‖sliced (s, t)‖) = (Iio (weight t)).indicator (fun _ => |a t|) := by
        funext s; by_cases hs' : s < weight t <;> simp [sliced, hs', Real.norm_eq_abs]
      change |a t| * weight t = ∫ s, ‖sliced (s, t)‖ ∂ds
      rw [heq, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        show Iio (weight t) ∩ Ioi (0 : ℝ) = Ioo 0 (weight t) by ext; exact and_comm,
        setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (hwt t), smul_eq_mul, mul_comm]
    have hsright (s : ℝ) : (∫ t, sliced (s, t) ∂du) = ∫ t in levels s, a t := by
      have hm : MeasurableSet {t | s < weight t} := measurableSet_lt measurable_const hwm
      change (∫ t, {t | s < weight t}.indicator a t ∂du) = _
      rw [integral_indicator hm, Measure.restrict_restrict hm,
        show {t | s < weight t} ∩ Ioo (0 : ℝ) 1 = levels s by ext t; exact and_comm]
    have hlayer : (∫ s, (∫ t in levels s, a t) ∂ds) = ∫ t, (t2Alpha * W t - K T t) * raw.v h t ∂du := by
      have heq : (∫ s, ∫ t in levels s, a t ∂volume ∂ds) = ∫ p, sliced p ∂(Measure.prod ds du) := by
        rw [integral_prod _ hsint]
        exact integral_congr_ae (ae_of_all _ fun s => (hsright s).symm)
      rw [heq, integral_prod_symm _ hsint]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
      exact (hsleft t).2.trans (haeq ht'.1)
    have hpos : (0 : ℝ) ≤ ∫ s, (∫ t in levels s, a t) ∂ds := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      change 0 ≤ ∫ t in levels s, a t
      have hl := layer_interval_alpha ha hvAnti s (fun _ _ => rfl)
      rw [hl.2.2.2.2]
      have hz : (sSup (insert 0 (levels s))) ^ (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := by
        have hi := hl.2.2.1
        refine ⟨Real.rpow_nonneg hi.1 _, ?_⟩
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hi.1 hi.2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rcases eq_or_lt_of_le hz.1 with hz0 | hz0
      · rw [← hz0, hpref0]
      · exact (hpref_pos _ ⟨hz0, hz.2⟩).le
    rw [hlayer] at hpos
    have hsub : (∫ t, (t2Alpha * W t - K T t) * raw.v h t ∂du) =
        t2Alpha * (∫ t, W t * raw.v h t ∂du) - ∫ t, K T t * raw.v h t ∂du := by
      have heq : (fun t => (t2Alpha * W t - K T t) * raw.v h t) =
          fun t => t2Alpha * (W t * raw.v h t) - K T t * raw.v h t := by funext t; ring
      rw [heq, integral_sub (hwv.const_mul t2Alpha) hkv, integral_const_mul]
    linarith
  have hvar_le_kv : variance (raw.Z h) ≤ ∫ t, K T t * raw.v h t ∂du := hvar_le_e.trans he_le_kv
  have hvar_le_alpha : variance (raw.Z h) ≤ t2Alpha * ∫ t, W t * raw.v h t ∂du :=
    hvar_le_kv.trans hkv_le_alpha
  have hr1_integrand : Integrable (fun u => (bulkLaw u + bulkLaw u ^ 2) * eulerDeficit h u) du := by
    have heq : (fun u => (bulkLaw u + bulkLaw u ^ 2) * eulerDeficit h u) =
        fun u => raw.power h * Z.eulerWeight u - bulkTerm h u := by
      funext u; unfold eulerDeficit Z.eulerWeight bulkTerm; ring
    rw [heq]
    exact (Z.eulerWeight_integrates.1.const_mul (raw.power h)).sub hbulkInt
  have hr1_eq : reserveOne h =
      t2LambdaOne * ((9 / 10) * raw.power h - (3 / 2) * ∫ u, bulkTerm h u ∂du) := by
    unfold reserveOne
    have heq : (fun u => (bulkLaw u + bulkLaw u ^ 2) * eulerDeficit h u) =
        fun u => raw.power h * Z.eulerWeight u - bulkTerm h u := by
      funext u; unfold eulerDeficit Z.eulerWeight bulkTerm; ring
    rw [heq, integral_sub (Z.eulerWeight_integrates.1.const_mul (raw.power h)) hbulkInt,
      integral_const_mul, Z.eulerWeight_integrates.2]
    ring
  have hr1_nn : 0 ≤ reserveOne h := by
    unfold reserveOne
    refine mul_nonneg (by norm_num [t2LambdaOne]) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hB := ((h9 hh).2.2 u hu.1).2.2.2.1.2
    exact mul_nonneg (add_nonneg (S.bulkLaw_nonneg u) (sq_nonneg _)) (sub_nonneg.mpr hB)
  exact ⟨hr1_eq, hvar_le_alpha, hei, hkv, hwv, hplus, hminus, hvar_le_kv, hkv_le_alpha,
    hr1_integrand, hr1_nn⟩

private theorem reserves_r2 (h7 : L7Statement) (h9 : L9Statement) (h11c : L11cStatement)
    (h12 : L12Statement) {h : R3 → ℝ} {cap decay : ℝ} (ht : TrialDensity h cap decay) :
    (reserveTwo h ≤ (3 / 8) * t2LambdaTwo * ∫ t, W t * raw.v h t ∂du) ∧
    Integrable (derivativeReserveKernel h) (Measure.prod du ν) ∧
    Integrable (fun u => W u * ‖raw.GZ h u‖ ^ 2) du ∧
    0 ≤ reserveTwo h ∧
    (reserveTwo h = (3 / 8) * t2LambdaTwo * ∫ u, W u * ‖raw.GZ h u‖ ^ 2 ∂du) := by
  have hh : PositiveDensity h cap decay := ht.positive
  have hm1 : 1 ≤ raw.mass h := ht.mass_ge_one
  have : SFinite ν := by unfold Units.space; infer_instance
  obtain ⟨_, _, hwv, _, _, _, _, _, hWbound, _⟩ := Z.l16_of h9 h11c hh
  obtain ⟨_, _, _, hvLower, _, _, _⟩ := h11c hh
  have hW_GZ_int : Integrable (fun u => W u * ‖raw.GZ h u‖ ^ 2) du := by
    refine hwv.mono' ?_ ?_
    · exact (Z.W_continuous.measurable.aemeasurable.mul
        ((h12 hh).1.2.1.aestronglyMeasurable.norm.aemeasurable.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hW0 := (hWbound u (Ioo_subset_Icc_self hu)).1
      have hG : raw.GZ h u = deriv (raw.Z h) u := ite_eq_left hu.1
      rw [Real.norm_of_nonneg (mul_nonneg hW0 (sq_nonneg _)), hG]
      exact mul_le_mul_of_nonneg_left (hvLower u ⟨hu.1, hu.2.le⟩).1 hW0
  have hgradq_eq {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (y : R3) :
      ∇ (raw.q h u) y =
        ((raw.r h u y ^ 2)⁻¹ * (raw.P h y (raw.r h u y))⁻¹) • raw.V h y (raw.r h u y) := by
    have hum : u ∈ Ioo 0 (raw.mass h) := ⟨hu.1, hu.2.trans_le hm1⟩
    obtain ⟨_, _, _, hr_pos, _, hP_pos, _, hr_grad, _⟩ := (X.l4 hh).2.2.1 u hum y
    have hq_fun : raw.q h u = fun z => (raw.r h u z)⁻¹ := by
      funext z; rw [Units.q, ite_eq_left hum]
    rw [hq_fun]
    have hfd := (hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt y (hasGradientAt_iff_hasFDerivAt.mp hr_grad)
    have hgr : HasGradientAt (fun z => (raw.r h u z)⁻¹)
        ((-(raw.r h u y ^ 2)⁻¹) • (-(raw.P h y (raw.r h u y))⁻¹ • raw.V h y (raw.r h u y))) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfd.congr_fderiv ?_
      ext v
      simp [smul_apply, smul_eq_mul]
    rw [hgr.gradient, smul_smul, neg_mul_neg]
  have hderiv_aesm : AEStronglyMeasurable (derivativeReserveKernel h) (Measure.prod du ν) := by
    let G : ℝ × R3 → ℝ := fun p =>
      W p.1 * ‖((raw.r h p.1 p.2 ^ 2)⁻¹ * (raw.P h p.2 (raw.r h p.1 p.2))⁻¹) •
        raw.V h p.2 (raw.r h p.1 p.2)‖ ^ 2
    have hr_cont : ContinuousOn (fun p : ℝ × R3 => raw.r h p.1 p.2) {p | p.1 ∈ Ioo 0 (raw.mass h)} :=
      (X.l4 hh).2.1.continuousOn
    have hP_cont : ContinuousOn (fun p : ℝ × R3 => raw.P h p.2 (raw.r h p.1 p.2))
        {p | p.1 ∈ Ioo 0 (raw.mass h)} := by
      have h3 := X.l3 hh
      have hcont : Continuous (fun q : R3 × ℝ => 3 * q.2 ^ 2 * sphereMean h q.1 q.2) :=
        (continuous_const.mul (continuous_snd.pow 2)).mul h3.1.continuous
      refine (hcont.continuousOn.comp (continuousOn_snd.prodMk hr_cont) (fun _ _ => mem_univ _)).congr ?_
      intro p hp
      have hrp := ((X.l4 hh).2.2.1 p.1 hp p.2).2.2.2.1
      exact (h3.2.2.2.2.2.1 p.2 (raw.r h p.1 p.2) hrp).2.2.1
    have hV_cont : ContinuousOn (fun p : ℝ × R3 => raw.V h p.2 (raw.r h p.1 p.2))
        {p | p.1 ∈ Ioo 0 (raw.mass h)} := by
      have h3 := X.l3 hh
      have hcont : Continuous (fun q : R3 × ℝ => (3 * q.2 ^ 2) • sphereMoment h q.1 q.2) :=
        (continuous_const.mul (continuous_snd.pow 2)).smul h3.2.1.continuous
      refine (hcont.continuousOn.comp (continuousOn_snd.prodMk hr_cont) (fun _ _ => mem_univ _)).congr ?_
      intro p hp
      have hrp := ((X.l4 hh).2.2.1 p.1 hp p.2).2.2.2.1
      exact (h3.2.2.2.2.2.1 p.2 (raw.r h p.1 p.2) hrp).2.2.2.1
    have hG_cont : ContinuousOn G {p | p.1 ∈ Ioo 0 (raw.mass h)} := by
      dsimp only [G]
      refine (Z.W_continuous.continuousOn.comp continuousOn_fst (fun _ _ => mem_univ _)).mul ?_
      refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
      refine ContinuousOn.smul (ContinuousOn.mul
        ((hr_cont.pow 2).inv₀ (fun p hp => pow_ne_zero 2 ((X.l4 hh).2.2.1 p.1 hp p.2).2.2.2.1.ne'))
        (hP_cont.inv₀ (fun p hp => ((X.l4 hh).2.2.1 p.1 hp p.2).2.2.2.2.2.1.ne'))) hV_cont
    have hG_aesm : AEStronglyMeasurable G (Measure.prod du ν) := by
      have hsub : Ioo (0 : ℝ) 1 ×ˢ (univ : Set R3) ⊆ {p : ℝ × R3 | p.1 ∈ Ioo 0 (raw.mass h)} :=
        fun p hp => ⟨hp.1.1, hp.1.2.trans_le hm1⟩
      have hrestr : (Measure.prod du ν).restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set R3)) =
          Measure.prod du ν := by
        rw [Measure.restrict_prod_eq_prod_univ,
          Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ), inter_self]
      rw [← hrestr]
      exact (hG_cont.mono hsub).aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
    refine hG_aesm.congr ?_
    have hmem : ∀ᵐ p : ℝ × R3 ∂(Measure.prod du ν), p.1 ∈ Ioo (0 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).mpr
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ae_of_all _ fun _ => hu)
    filter_upwards [hmem] with p hp
    dsimp [G, derivativeReserveKernel]
    rw [hgradq_eq hp p.2]
  have hderiv_slice {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
      Integrable (fun y => derivativeReserveKernel h (u, y)) ν ∧
        (∫ y, derivativeReserveKernel h (u, y) ∂ν) = (9 / 4) * (W u * ‖raw.GZ h u‖ ^ 2) := by
    obtain ⟨hrep, hZderiv, _⟩ := (h7 hh).2.2.2.2.2.2.2.2.2.2.2.2 u hu.1
    have hsqInt : Integrable (fun y => ‖∇ (raw.q h u) y‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm hrep.1.aestronglyMeasurable).mp hrep.1
    have hnorm : ‖raw.field (∇ (raw.q h u))‖ ^ 2 = ∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hrep.2.mono fun y hy => ?_)
      dsimp only at hy ⊢
      rw [hy, real_inner_self_eq_norm_sq]
    have hGZ_eq : raw.GZ h u = (2 / 3 : ℝ) • raw.field (∇ (raw.q h u)) := by
      rw [Units.GZ, ite_eq_left hu.1, hZderiv.deriv]
    have hGZ_sq : ‖raw.GZ h u‖ ^ 2 = (4 / 9) * ∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν := by
      rw [hGZ_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), mul_pow, hnorm]
      ring
    refine ⟨hsqInt.const_mul (W u), ?_⟩
    change (∫ y, W u * ‖∇ (raw.q h u) y‖ ^ 2 ∂ν) = _
    rw [integral_const_mul, hGZ_sq]
    ring
  have hderiv_int : Integrable (derivativeReserveKernel h) (Measure.prod du ν) := by
    refine (integrable_prod_iff hderiv_aesm).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (hderiv_slice hu).1
    · refine (hW_GZ_int.const_mul (9 / 4)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hW0 := (hWbound u (Ioo_subset_Icc_self hu)).1
      have hnn : ∀ y, ‖derivativeReserveKernel h (u, y)‖ = derivativeReserveKernel h (u, y) := fun y =>
        Real.norm_of_nonneg (mul_nonneg hW0 (sq_nonneg _))
      simp_rw [hnn]
      exact (hderiv_slice hu).2.symm
  have hr2_eq : reserveTwo h = (3 / 8) * t2LambdaTwo * ∫ u, W u * ‖raw.GZ h u‖ ^ 2 ∂du := by
    unfold reserveTwo
    rw [integral_prod _ hderiv_int]
    have hcongr : (∫ u, (∫ y, derivativeReserveKernel h (u, y) ∂ν) ∂du) =
        ∫ u, (9 / 4 : ℝ) * (W u * ‖raw.GZ h u‖ ^ 2) ∂du := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (hderiv_slice hu).2
    rw [hcongr, integral_const_mul]
    ring
  have hr2_nn : 0 ≤ reserveTwo h := by
    rw [hr2_eq]
    refine mul_nonneg (by norm_num [t2LambdaTwo]) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg (hWbound u (Ioo_subset_Icc_self hu)).1 (sq_nonneg _)
  have hr2_le : reserveTwo h ≤ (3 / 8) * t2LambdaTwo * ∫ t, W t * raw.v h t ∂du := by
    rw [hr2_eq]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae hW_GZ_int hwv ?_) (by norm_num [t2LambdaTwo])
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hW0 := (hWbound u (Ioo_subset_Icc_self hu)).1
    have hG : raw.GZ h u = deriv (raw.Z h) u := ite_eq_left hu.1
    rw [hG]
    exact mul_le_mul_of_nonneg_left (hvLower u ⟨hu.1, hu.2.le⟩).1 hW0
  exact ⟨hr2_le, hderiv_int, hW_GZ_int, hr2_nn, hr2_eq⟩

/-- Stability reserves `T2L2Statement`, conditional only on Cluster Y premises. -/
theorem reserves_of (h7 : L7Statement) (h9 : L9Statement) (h11c : L11cStatement)
    (h12 : L12Statement) (h17 : L17Statement) : T2L2Statement := by
  intro h cap decay ht
  obtain ⟨hr1_eq, hvar_le_alpha, hei, hkv, hwv, hplus, hminus, hvar_le_kv, hkv_le_alpha,
    hr1_integrand, hr1_nn⟩ := reserves_abel_and_r1 h9 h11c h12 h17 l2Certificate ht.positive
  obtain ⟨hr2_le, hderiv_int, hW_GZ_int, hr2_nn, hr2_eq⟩ := reserves_r2 h7 h9 h11c h12 ht
  exact ⟨hr1_eq, hvar_le_alpha, hr2_le, hei, hkv, hwv, hplus, hminus, hvar_le_kv, hkv_le_alpha,
    hr1_integrand, hr1_nn, hderiv_int, hW_GZ_int, hr2_nn, hr2_eq⟩

end

end LiebOxford.Blueprint.T2.A
