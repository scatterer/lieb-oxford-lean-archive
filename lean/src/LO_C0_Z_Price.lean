import LO_C0_Z_Average
import LO_C0_Z_Angular
import LO_C0_Z_Tail
import LO_C0_W_Coulomb
import LO_C0_X_Green
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ENNReal Gradient
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Z

noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space
local notation "du" => volume.restrict (Ioo (0 : ℝ) 1)

private theorem chargeMeasure_restrict_Ioo :
    chargeMeasure.restrict (Ioo (0 : ℝ) 1) = chargeMeasure := by
  ext s hs
  rw [Measure.restrict_apply hs]
  have h0 : chargeMeasure (s \ Ioo (0 : ℝ) 1) = 0 :=
    measure_mono_null (fun u hu => hu.2) (ae_iff.mp charge_ae_interior)
  have hu : (s ∩ Ioo (0 : ℝ) 1) ∪ (s \ Ioo (0 : ℝ) 1) = s := inter_union_sdiff s _
  conv_rhs => rw [← hu]
  rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
    (hs.diff measurableSet_Ioo), h0, add_zero]

private theorem bulk_B_integrability {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (h9 : L9Statement) :
    Integrable (bulkTerm h) du ∧
    Integrable (fun u => bulkLaw u * raw.B h u) du ∧
    Integrable (raw.B h) chargeMeasure := by
  obtain ⟨_, hBc, hB⟩ := h9 hh
  have hI : 0 ≤ raw.power h := (X.densityIntegrability hh).2.2.2.1.le
  have hbm : AEMeasurable (raw.B h) du :=
    (hBc.continuousOn.mono Ioo_subset_Ioi_self).aemeasurable measurableSet_Ioo
  have hbulk : Integrable (bulkTerm h) du := by
    refine (eulerWeight_integrates.1.const_mul (raw.power h)).mono'
      (((S.bulkLaw_measurable.add (S.bulkLaw_measurable.pow_const 2)).aemeasurable.mul
        hbm).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hb := (hB u hu.1).2.2.2.1
    have hf := add_nonneg (S.bulkLaw_nonneg u) (sq_nonneg (bulkLaw u))
    rw [bulkTerm, Real.norm_of_nonneg (mul_nonneg hf hb.1.le)]
    exact (mul_le_mul_of_nonneg_left hb.2 hf).trans_eq (by unfold eulerWeight; ring)
  have hfB : Integrable (fun u => bulkLaw u * raw.B h u) du := by
    refine hbulk.mono' (S.bulkLaw_measurable.aemeasurable.mul hbm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hb := (hB u hu.1).2.2.2.1.1.le
    rw [Real.norm_of_nonneg (mul_nonneg (S.bulkLaw_nonneg u) hb)]
    dsimp only [bulkTerm]
    nlinarith [sq_nonneg (bulkLaw u), hb]
  have hfB_vol : Integrable (fun u => bulkLaw u * raw.B h u) volume := by
    have hfBon : IntegrableOn (fun u => bulkLaw u * raw.B h u) (Ioo (0 : ℝ) 1) volume := hfB
    refine (hfBon.integrable_indicator measurableSet_Ioo).congr (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · exact indicator_of_mem hu _
    · dsimp only
      rw [indicator_of_notMem hu, show bulkLaw u = 0 from ite_eq_right hu, zero_mul]
  have hB_charge : Integrable (raw.B h) chargeMeasure := by
    rw [chargeMeasure, integrable_withDensity_iff_integrable_smul'
      S.bulkLaw_measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (S.bulkLaw_nonneg _), smul_eq_mul] using hfB_vol
  exact ⟨hbulk, hfB, hB_charge⟩

private theorem Z_charge_integrable {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (h7 : L7Statement) :
    Integrable (raw.Z h) chargeMeasure ∧ Integrable (fun u => ‖raw.Z h u‖ ^ 2) chargeMeasure := by
  have : IsProbabilityMeasure chargeMeasure := l13Law.2.1
  let z := raw.Z h
  let m := raw.mass h
  have hm : 0 < m := (X.densityIntegrability hh).2.2.1
  have hZcont : ContinuousOn z (Ici 0) := (h7 hh).1
  have hZbound : ∀ u, 0 ≤ u → ‖z u‖ ^ 2 ≤ 2 * m * C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) :=
    fun u hu => ((h7 hh).2.2.2.2.2.2.2.2.2.2.1 u hu).2.2.2
  have hZaesm : AEStronglyMeasurable z chargeMeasure := by
    rw [← chargeMeasure_restrict_Ioo]
    exact (hZcont.mono (fun _ (hu : _ ∈ Ioo (0 : ℝ) 1) => hu.1.le)).aestronglyMeasurable measurableSet_Ioo
  let M2 := 2 * m * C ^ (1 / 3 : ℝ)
  have hM2 : 0 ≤ M2 := by
    have hC := hh.cap_pos.le
    dsimp [M2]; positivity
  have hsq : ∀ᵐ u ∂chargeMeasure, ‖z u‖ ^ 2 ≤ M2 := by
    filter_upwards [charge_ae_interior] with u hu
    have hr : u ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hu.1.le hu.2.le (by norm_num)
    exact (hZbound u hu.1.le).trans (mul_le_of_le_one_right hM2 hr)
  have hZsq : Integrable (fun u => ‖z u‖ ^ 2) chargeMeasure := by
    refine (integrable_const M2).mono' (hZaesm.norm.pow 2) ?_
    filter_upwards [hsq] with u hu
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hZ : Integrable z chargeMeasure := by
    refine (integrable_const (1 + M2)).mono' hZaesm ?_
    filter_upwards [hsq] with u hu
    nlinarith [sq_nonneg (‖z u‖ - 1)]
  exact ⟨hZ, hZsq⟩

private theorem Q_mean_represents {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (h7 : L7Statement) (hQgrad : ∀ y, Integrates chargeMeasure (fun u => stoppedGradient h u y) (∇ (raw.Q h) y))
    (hQmem : MemLp (∇ (raw.Q h)) 2 ν) (hZint : Integrable (raw.Z h) chargeMeasure) :
    Represents raw ((3 / 2 : ℝ) • ∫ u, raw.Z h u ∂chargeMeasure) (∇ (raw.Q h)) ∧
    (∫ y, ‖∇ (raw.Q h) y‖ ^ 2 ∂ν) = (9 / 4) * ‖∫ u, raw.Z h u ∂chargeMeasure‖ ^ 2 := by
  have : IsProbabilityMeasure chargeMeasure := l13Law.2.1
  have : SFinite ν := by unfold Units.space; infer_instance
  let Q := raw.Q h
  let z := raw.Z h
  let D₁ := greenBound (raw.mass h) A 2
  have hD₁ : 0 ≤ D₁ := by
    have hm := (X.densityIntegrability hh).2.2.1
    have ha := hh.decay_pos
    dsimp [D₁, greenBound]; norm_num; positivity
  let qField : raw.Field := hQmem.toLp (∇ Q)
  have hEq : (3 / 2 : ℝ) • ∫ u, z u ∂chargeMeasure = qField := by
    apply ext_inner_left ℝ
    intro W
    have hcommW : inner ℝ W (∫ u, z u ∂chargeMeasure) = ∫ u, inner ℝ W (z u) ∂chargeMeasure := by
      simpa only [innerSL_apply_apply] using ((innerSL ℝ W).integral_comp_comm hZint).symm
    let F : ℝ × R3 → ℝ := fun p => inner ℝ (W p.2) (stoppedGradient h p.1 p.2)
    have hFm : AEStronglyMeasurable F (chargeMeasure.prod ν) :=
      (Lp.aestronglyMeasurable W).comp_snd.inner
        ((X.l6 hh).2.1.const_smul (3 / 2 : ℝ)).aestronglyMeasurable
    have hWsq : Integrable (fun y => ‖W y‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable W)).mp (Lp.memLp W)
    have hDsq : Integrable (fun y : R3 => (D₁ / (1 + ‖y‖) ^ 2) ^ 2) ν := by
      have hmem := inverseSquare_memLp D₁
      refine ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem).congr (ae_of_all _ fun y => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (div_nonneg hD₁ (sq_nonneg _))]
    have hFint : Integrable F (chargeMeasure.prod ν) := by
      have hdom : Integrable (fun p : ℝ × R3 => (1 : ℝ) * (‖W p.2‖ ^ 2 + (D₁ / (1 + ‖p.2‖) ^ 2) ^ 2))
          (chargeMeasure.prod ν) := (integrable_const (1 : ℝ)).mul_prod (hWsq.add hDsq)
      refine hdom.mono' hFm ?_
      have hmem : ∀ᵐ p : ℝ × R3 ∂(chargeMeasure.prod ν), p.1 ∈ Ioo (0 : ℝ) 1 :=
        (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).mpr
          (charge_ae_interior.mono fun u hu => ae_of_all _ fun _ => hu)
      filter_upwards [hmem] with p hp
      have h6u := (X.l6 hh).2.2 p.1 hp.1.le
      have hGb : ‖stoppedGradient h p.1 p.2‖ ≤ D₁ / (1 + ‖p.2‖) ^ 2 := by
        rw [stoppedGradient_eq h6u.1]
        exact (h6u.2.2.2.2.1 p.2).2
      have h1 : ‖F p‖ ≤ ‖W p.2‖ * (D₁ / (1 + ‖p.2‖) ^ 2) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hGb (norm_nonneg _))
      have h2 : ‖W p.2‖ * (D₁ / (1 + ‖p.2‖) ^ 2) ≤ ‖W p.2‖ ^ 2 + (D₁ / (1 + ‖p.2‖) ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (‖W p.2‖ - D₁ / (1 + ‖p.2‖) ^ 2)]
      simpa only [one_mul] using h1.trans h2
    have hLHS : inner ℝ W ((3 / 2 : ℝ) • ∫ u, z u ∂chargeMeasure) =
        ∫ p, F p ∂(chargeMeasure.prod ν) := by
      rw [real_inner_smul_right, hcommW, ← integral_const_mul, integral_prod _ hFint]
      apply integral_congr_ae
      filter_upwards [charge_ae_interior] with u hu
      have hrep := ((h7 hh).2.2.2.2.2.2.2.2.2.2.1 u hu.1.le).1.2
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae (hrep.mono fun y hy => ?_)
      dsimp only at hy
      dsimp only [F, z, stoppedGradient]
      rw [hy, real_inner_smul_right]
    have hRHS : inner ℝ W qField = ∫ p, F p ∂(chargeMeasure.prod ν) := by
      rw [L2.inner_def, integral_prod_symm _ hFint]
      refine integral_congr_ae (hQmem.coeFn_toLp.mono fun y hy => ?_)
      dsimp only [qField, Q]
      rw [hy, ← (hQgrad y).2]
      simpa only [innerSL_apply_apply] using ((innerSL ℝ (W y)).integral_comp_comm (hQgrad y).1).symm
    exact hLHS.trans hRHS.symm
  refine ⟨⟨hQmem, by rw [hEq]; exact hQmem.coeFn_toLp⟩, ?_⟩
  have h1 : ‖qField‖ ^ 2 = ∫ y, ‖∇ Q y‖ ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hQmem.coeFn_toLp.mono fun y hy => ?_)
    dsimp only [qField, Q]
    rw [hy, real_inner_self_eq_norm_sq]
  rw [← h1, ← hEq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  ring

private theorem Q_weakPair_compact {h : R3 → ℝ} {C A : ℝ} (hh : PositiveDensity h C A)
    (hQc : ContDiff ℝ 1 (raw.Q h))
    (hQdec : FieldDecay (raw.Q h) (greenBound (raw.mass h) A 1) (greenBound (raw.mass h) A 2))
    (hQgrad : ∀ y, Integrates chargeMeasure (fun u => stoppedGradient h u y) (∇ (raw.Q h) y)) :
    ∀ w, ContDiff ℝ 1 w → HasCompactSupport w → WeakPair (raw.Q h) (h - raw.pool h) w := by
  have : IsProbabilityMeasure chargeMeasure := l13Law.2.1
  have : SFinite ν := by unfold Units.space; infer_instance
  let b := raw.pool h
  let Q := raw.Q h
  let D₀ := greenBound (raw.mass h) A 1
  let D₁ := greenBound (raw.mass h) A 2
  have hD₀ : 0 ≤ D₀ := by
    have hm := (X.densityIntegrability hh).2.2.1; have ha := hh.decay_pos
    dsimp [D₀, greenBound]; norm_num; positivity
  have hD₁ : 0 ≤ D₁ := by
    have hm := (X.densityIntegrability hh).2.2.1; have ha := hh.decay_pos
    dsimp [D₁, greenBound]; norm_num; positivity
  have hhInt : Integrable h ν := (X.densityIntegrability hh).1
  obtain ⟨hbMeas, _, hbCap, hSlice, _, _⟩ := l13 hh
  have hSmeas : Measurable (fun p : ℝ × R3 => raw.S h p.1 p.2) := (X.l4 hh).2.2.2.2.2.2.2.1
  have hScap : ∀ u y, raw.S h u y ∈ Icc 0 C := (X.l4 hh).2.2.2.2.2.2.2.2.1
  have hLawMass : (∫ u, bulkLaw u ∂du) = 1 := by
    rw [show (∫ u, bulkLaw u ∂du) = ∫ u in (0 : ℝ)..1, bulkLaw u from integral_Ioo_as_interval zero_le_one]
    exact OneSided.C.primF_bulk_of_ge_one le_rfl
  intro w hw hws
  have hgwCont : Continuous (∇ w) := S.gradient_continuous hw
  have hgwSupp : HasCompactSupport (∇ w) := S.gradient_compact hws
  have hwInt : Integrable (fun y => ‖w y‖) ν :=
    integrable_raw_iff.mpr (hw.continuous.norm.integrable_of_hasCompactSupport (hws.comp_left norm_zero))
  have hgwInt : Integrable (fun y => ‖∇ w y‖) ν :=
    integrable_raw_iff.mpr (hgwCont.norm.integrable_of_hasCompactSupport (hgwSupp.comp_left norm_zero))
  have hkw : Integrable ((h - b) * w) ν := by
    refine (hwInt.const_mul C).mono'
      ((hh.smooth.continuous.measurable.sub hbMeas).mul hw.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    change ‖(h y - b y) * w y‖ ≤ C * ‖w y‖
    rw [norm_mul]
    have hhb : ‖h y - b y‖ ≤ C := by
      rw [Real.norm_eq_abs]
      exact abs_sub_le_iff.mpr ⟨by linarith [hh.bounded y, (hbCap y).1],
        by linarith [(hh.pos y).le, (hbCap y).2]⟩
    exact mul_le_mul_of_nonneg_right hhb (norm_nonneg _)
  have hinnerInt : Integrable (fun y => inner ℝ (∇ Q y) (∇ w y)) ν := by
    refine (hgwInt.const_mul D₁).mono'
      ((S.gradient_continuous hQc).inner hgwCont).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have hQb : ‖∇ Q y‖ ≤ D₁ :=
      (hQdec y).2.trans (div_le_self hD₁ (by nlinarith [norm_nonneg y, sq_nonneg ‖y‖]))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hQb (norm_nonneg _))
  have hslice_eq (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      (∫ y, inner ℝ (stoppedGradient h u y) (∇ w y) ∂ν) =
        3 * ∫ y, (h y - raw.S h u y) * w y ∂ν := by
    have h6u := (X.l6 hh).2.2 u hu.1.le
    have hψ2 : ContDiff ℝ 2 (raw.psi h u) := contDiff_const.mul h6u.1
    have hψ1 : ContDiff ℝ 1 (raw.psi h u) := hψ2.of_le (by norm_num)
    have hψdec : FieldDecay (raw.psi h u) ((2 / 3) * D₀) ((2 / 3) * D₁) := by
      intro y
      constructor
      · change |(2 / 3 : ℝ) * raw.U h u y| ≤ _
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (h6u.2.2.2.2.1 y).1 (by norm_num)
      · rw [psi_gradient h6u.1 y, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
          mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (h6u.2.2.2.2.1 y).2 (by norm_num)
    let k : R3 → ℝ := fun y => (2 / 3 : ℝ) * (h y - raw.S h u y)
    have hklap : ∀ y, k y = -S.testLaplacian (raw.psi h u) y / 3 := by
      intro y
      have hl := (h6u.2.2.2.2.2 y).2.1
      dsimp [k]; linarith
    have hkInt : Integrable k ν := (hhInt.sub h6u.2.1.1).const_mul (2 / 3)
    have hkBdd : ∃ B : ℝ, ∀ᵐ y ∂ν, |k y| ≤ B := by
      refine ⟨(2 / 3) * C, ae_of_all _ fun y => ?_⟩
      dsimp [k]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact mul_le_mul_of_nonneg_left
        (abs_sub_le_iff.mpr ⟨by linarith [hh.bounded y, (hScap u y).1],
          by linarith [(hh.pos y).le, (hScap u y).2]⟩) (by norm_num)
    have hwp := ((X.l5 hψ1 hψdec).1 hψ2 hklap hkInt hkBdd).2.2 w hw hws
    have hmul := congrArg (fun r => (3 / 2 : ℝ) * r) hwp.2.2
    have hL : (3 / 2 : ℝ) * (∫ y, inner ℝ (∇ (raw.psi h u) y) (∇ w y) ∂ν) =
        ∫ y, inner ℝ (stoppedGradient h u y) (∇ w y) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [stoppedGradient]
      rw [real_inner_smul_left]
    have hR : (3 / 2 : ℝ) * (3 * ∫ y, k y * w y ∂ν) =
        3 * ∫ y, (h y - raw.S h u y) * w y ∂ν := by
      have he : (fun y => k y * w y) = fun y => (2 / 3 : ℝ) * ((h y - raw.S h u y) * w y) := by
        funext y; dsimp [k]; ring
      rw [he, integral_const_mul]
      ring
    dsimp only at hmul
    rw [hL, hR] at hmul
    exact hmul
  let LP : ℝ × R3 → ℝ := fun p => inner ℝ (stoppedGradient h p.1 p.2) (∇ w p.2)
  let RP : ℝ × R3 → ℝ := fun p => (h p.2 - raw.S h p.1 p.2) * w p.2
  have hLPm : Measurable LP := by
    have hG : Measurable (fun p : ℝ × R3 => stoppedGradient h p.1 p.2) :=
      (X.l6 hh).2.1.const_smul (3 / 2 : ℝ)
    have hW : Measurable (fun p : ℝ × R3 => ∇ w p.2) :=
      hgwCont.measurable.comp measurable_snd
    exact continuous_inner.measurable.comp (hG.prodMk hW)
  have hRPm : Measurable RP :=
    ((hh.smooth.continuous.measurable.comp measurable_snd).sub hSmeas).mul
      (hw.continuous.measurable.comp measurable_snd)
  have hLPi : Integrable LP (chargeMeasure.prod ν) := by
    have hdom : Integrable (fun p : ℝ × R3 => (1 : ℝ) * (D₁ * ‖∇ w p.2‖)) (chargeMeasure.prod ν) :=
      (integrable_const (1 : ℝ)).mul_prod (hgwInt.const_mul D₁)
    refine hdom.mono' hLPm.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p : ℝ × R3 ∂(chargeMeasure.prod ν), p.1 ∈ Ioo (0 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).mpr
        (charge_ae_interior.mono fun u hu => ae_of_all _ fun _ => hu)
    filter_upwards [hmem] with p hp
    have h6u := (X.l6 hh).2.2 p.1 hp.1.le
    have hGb : ‖stoppedGradient h p.1 p.2‖ ≤ D₁ := by
      rw [stoppedGradient_eq h6u.1]
      exact (h6u.2.2.2.2.1 p.2).2.trans (div_le_self hD₁ (by nlinarith [norm_nonneg p.2, sq_nonneg ‖p.2‖]))
    simpa only [one_mul] using (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hGb (norm_nonneg _))
  have hRPi : Integrable RP (chargeMeasure.prod ν) := by
    have hdom : Integrable (fun p : ℝ × R3 => (1 : ℝ) * (C * ‖w p.2‖)) (chargeMeasure.prod ν) :=
      (integrable_const (1 : ℝ)).mul_prod (hwInt.const_mul C)
    refine hdom.mono' hRPm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change ‖(h p.2 - raw.S h p.1 p.2) * w p.2‖ ≤ 1 * (C * ‖w p.2‖)
    rw [one_mul, norm_mul]
    have hhb : ‖h p.2 - raw.S h p.1 p.2‖ ≤ C := by
      rw [Real.norm_eq_abs]
      exact abs_sub_le_iff.mpr ⟨by linarith [hh.bounded p.2, (hScap p.1 p.2).1],
        by linarith [(hh.pos p.2).le, (hScap p.1 p.2).2]⟩
    exact mul_le_mul_of_nonneg_right hhb (norm_nonneg _)
  refine ⟨hkw, hinnerInt, ?_⟩
  calc
    (∫ y, inner ℝ (∇ Q y) (∇ w y) ∂ν)
        = ∫ y, ∫ u, LP (u, y) ∂chargeMeasure ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only [Q, LP]
          rw [← (hQgrad y).2]
          have hcomm := ((innerSL ℝ (∇ w y)).integral_comp_comm (hQgrad y).1).symm
          simpa only [innerSL_apply_apply, real_inner_comm (∇ w y)] using hcomm
    _ = ∫ p, LP p ∂(chargeMeasure.prod ν) := (integral_prod_symm _ hLPi).symm
    _ = ∫ u, ∫ y, LP (u, y) ∂ν ∂chargeMeasure := integral_prod _ hLPi
    _ = 3 * ∫ u, ∫ y, RP (u, y) ∂ν ∂chargeMeasure := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [charge_ae_interior] with u hu
          exact hslice_eq u hu
    _ = 3 * ∫ p, RP p ∂(chargeMeasure.prod ν) := by rw [integral_prod _ hRPi]
    _ = 3 * ∫ y, ∫ u, RP (u, y) ∂chargeMeasure ∂ν := by rw [integral_prod_symm _ hRPi]
    _ = 3 * ∫ y, (h y - b y) * w y ∂ν := by
          congr 1
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          rw [charge_integral]
          have heq : (fun u => bulkLaw u • RP (u, y)) =
              fun u => bulkLaw u * (h y * w y) - (bulkLaw u * raw.S h u y) * w y := by
            funext u; dsimp [RP]; ring
          rw [heq, integral_sub (S.bulkLaw_integrable.integrableOn.mul_const _)
            ((hSlice y).mul_const _), integral_mul_const, integral_mul_const, hLawMass, one_mul]
          change h y * w y - b y * w y = _
          ring

theorem l15_of (h7 : L7Statement) (h9 : L9Statement) : L15Statement := by
  intro h C A hh
  dsimp only
  have : IsProbabilityMeasure chargeMeasure := l13Law.2.1
  have : SFinite ν := by unfold Units.space; infer_instance
  let m := raw.mass h
  let b := raw.pool h
  let Q := raw.Q h
  let D₀ := greenBound m A 1
  have hhInt : Integrable h ν := (X.densityIntegrability hh).1
  have hD₀ : 0 ≤ D₀ := by
    have hm := (X.densityIntegrability hh).2.2.1
    have ha := hh.decay_pos; dsimp [D₀, greenBound]; norm_num; positivity
  obtain ⟨hbMeas, hbAdm, hbCap, _, _, _, hbOne, _, _, _, _, hQ13⟩ := l13 hh
  have hbAbs : (fun y => |b y|) = b := funext fun y => abs_of_nonneg (hbCap y).1
  have hbInt : Integrable b ν := hbAbs ▸ hbOne.1
  have hhb_bound (y : R3) : |h y - b y| ≤ C :=
    abs_sub_le_iff.mpr ⟨by linarith [hh.bounded y, (hbCap y).1], by linarith [(hh.pos y).le, (hbCap y).2]⟩
  obtain ⟨hBulkInt, _, _⟩ := bulk_B_integrability hh h9
  obtain ⟨hZint, hZsqInt⟩ := Z_charge_integrable hh h7
  obtain ⟨hQc, hQdec, _, hQgrad, hQmem⟩ :=
    Q_average hh X.densityIntegrability X.l6 (fun y => (hQ13 y).2.2.2.2.2.1)
  obtain ⟨hQrep, _⟩ := Q_mean_represents hh h7 hQgrad hQmem hZint
  have hQweak := Q_weakPair_compact hh hQc hQdec hQgrad
  have h5_2 := (X.l5 hQc hQdec).2 (hhInt.sub hbInt) hQweak
  have h5_en := h5_2.2 ⟨C, ae_of_all _ hhb_bound⟩ (funext fun y => (hQ13 y).2.2.2.2.2.2)
  have hGradQsqInt : Integrable (fun y => ‖∇ Q y‖ ^ 2) ν := h5_en.2.2.1
  have hEnergyEq : raw.energy (h - b) = (1 / 6) * ∫ y, ‖∇ Q y‖ ^ 2 ∂ν := h5_en.2.2.2
  have hhQInt : Integrable (h * Q) ν := by
    refine (hhInt.const_mul D₀).mono'
      (hh.smooth.continuous.measurable.mul hQc.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    change ‖h y * Q y‖ ≤ D₀ * h y
    rw [norm_mul, Real.norm_of_nonneg (hh.pos y).le, Real.norm_eq_abs, mul_comm D₀]
    exact mul_le_mul_of_nonneg_left
      ((hQdec y).1.trans (div_le_self hD₀ (by linarith [norm_nonneg y]))) (hh.pos y).le
  have hbQInt : Integrable (b * Q) ν := by
    refine (hbInt.const_mul D₀).mono'
      (hbMeas.mul hQc.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    change ‖b y * Q y‖ ≤ D₀ * b y
    rw [norm_mul, Real.norm_of_nonneg (hbCap y).1, Real.norm_eq_abs, mul_comm D₀]
    exact mul_le_mul_of_nonneg_left
      ((hQdec y).1.trans (div_le_self hD₀ (by linarith [norm_nonneg y]))) (hbCap y).1
  exact ⟨hbAdm, hBulkInt, hZint, hZsqInt, hQc, hQdec, hQrep, hQweak,
    hGradQsqInt, hEnergyEq, hhQInt, hbQInt⟩

end

end LiebOxford.Blueprint.C0.Z
