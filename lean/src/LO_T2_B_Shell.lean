import LO_T2_B_WeakGrad
import LO1486_S_Green
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Compact-to-Decaying Weak Testing and Probability Shells (Lemma 3, Parts 2 & 3)

Proves:
* Part 2: extension of finite-signed-source weak identities from `C_c¹` tests to `DecayingTest`
  via smooth spatial cutoffs, mollification, and `L²` translation continuity;
* Part 3: probability shell measure, `DecayingTest (shellPotential x ε) (shellGradient x ε)`,
  exact shell self-energy `3 / ε`, weak pairing against any `DecayingTest`, disjoint-shell Newton
  average for `2 * ε < ‖x - z‖`, and the continuous trace limit as `ε ↓ 0`.
-/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped NNReal ENNReal Topology Gradient BigOperators Convolution
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

namespace LiebOxford.Blueprint.T2.B

noncomputable section

local notation "ν" => Units.raw.space

/-! ### Auxiliary raw-measure `MemLp` conversion and mollifiers -/

lemma memLp_two_raw_iff {E : Type*} [NormedAddCommGroup E] {f : R3 → E} :
    MemLp f 2 ν ↔ MemLp f 2 volume := by
  have hc3 : (0 : ℝ) < c ^ 3 := pow_pos c_pos 3
  have hvol : (volume : Measure R3) = ENNReal.ofReal (c ^ 3)⁻¹ • ν := by
    rw [Units.space, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc3.le),
      inv_mul_cancel₀ hc3.ne', ENNReal.ofReal_one, one_smul]
  constructor
  · intro hf
    have haesm : AEStronglyMeasurable f volume := by
      rw [hvol]; exact hf.aestronglyMeasurable.smul_measure _
    rw [memLp_two_iff_integrable_sq_norm haesm]
    exact C0.Z.integrable_raw_iff.mp ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  · intro hf
    have haesm : AEStronglyMeasurable f ν := by
      rw [Units.space]; exact hf.aestronglyMeasurable.smul_measure _
    rw [memLp_two_iff_integrable_sq_norm haesm]
    exact C0.Z.integrable_raw_iff.mpr ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)

lemma memLp_two_integrable_inner {μ : Measure R3} {F G : R3 → R3}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun y => inner ℝ (F y) (G y)) μ := by
  have hFsq : Integrable (fun y => ‖F y‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hGsq : Integrable (fun y => ‖G y‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  refine (hFsq.add hGsq).mono' (continuous_inner.comp_aestronglyMeasurable (hF.aestronglyMeasurable.prodMk hG.aestronglyMeasurable))
    (ae_of_all _ fun y => ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (F y) (G y)
  nlinarith [sq_nonneg (‖F y‖ - ‖G y‖)]

private lemma hasCompactSupport_norm_sq {f : R3 → R3} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hf fun x hx =>
    subset_tsupport f fun h0 => by simp [h0] at hx

private def shellMollBump (n : ℕ) : ContDiffBump (0 : R3) where
  rIn := (2 * ((n : ℝ) + 1))⁻¹
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    linarith

private def radialBump : ContDiffBump (0 : R3) := ⟨1, 2, by norm_num, by norm_num⟩

/-! ### Part 2: Compact-to-decaying test extension for finite signed sources -/

/-- Continuity of spatial translation in `L²(volume; R3)`. -/
private lemma tendsto_integral_sq_sub_translate {F : R3 → R3} (hF : MemLp F 2 volume) :
    Tendsto (fun z : R3 => ∫ x : R3, ‖F (x - z) - F x‖ ^ 2) (𝓝 (0 : R3)) (𝓝 0) := by
  have hFsq : Integrable (fun x : R3 => ‖F x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have happrox : ∀ ε > (0 : ℝ), ∃ g : R3 → R3, Continuous g ∧ HasCompactSupport g ∧
      (∫ x : R3, ‖F x - g x‖ ^ 2) < ε := by
    intro ε hε
    let F₀ : R3 → R3 := hF.aestronglyMeasurable.mk F
    have hF₀_sm : StronglyMeasurable F₀ := hF.aestronglyMeasurable.stronglyMeasurable_mk
    have hF₀_ae : F =ᵐ[volume] F₀ := hF.aestronglyMeasurable.ae_eq_mk
    have hF₀_sq : Integrable (fun x : R3 => ‖F₀ x‖ ^ 2) volume :=
      hFsq.congr (hF₀_ae.mono fun x hx => by dsimp only; rw [hx])
    let trunc (n : ℕ) (x : R3) : R3 :=
      if ‖x‖ ≤ (n : ℝ) + 1 ∧ ‖F₀ x‖ ≤ (n : ℝ) + 1 then F₀ x else 0
    have htrunc_sm (n : ℕ) : StronglyMeasurable (trunc n) := by
      have hset : MeasurableSet {x : R3 | ‖x‖ ≤ (n : ℝ) + 1 ∧ ‖F₀ x‖ ≤ (n : ℝ) + 1} :=
        (measurableSet_le continuous_norm.measurable measurable_const).inter
          (measurableSet_le hF₀_sm.measurable.norm measurable_const)
      exact StronglyMeasurable.ite hset hF₀_sm stronglyMeasurable_const
    have htrunc_lim : Tendsto (fun n => ∫ x : R3, ‖F₀ x - trunc n x‖ ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : R3, (0 : ℝ) from by simp]
      refine tendsto_integral_of_dominated_convergence (fun x => ‖F₀ x‖ ^ 2)
        (fun n => ((hF₀_sm.sub (htrunc_sm n)).norm.pow 2).aestronglyMeasurable) hF₀_sq
        (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [trunc]
        split_ifs
        · simp
        · simp
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x‖ ‖F₀ x‖)
        refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
        have h1 : ‖x‖ ≤ (n : ℝ) + 1 := by
          have : ‖x‖ < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
          linarith
        have h2 : ‖F₀ x‖ ≤ (n : ℝ) + 1 := by
          have : ‖F₀ x‖ < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
          linarith
        simp [trunc, h1, h2]
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp htrunc_lim (ε / 4) (by linarith)).exists
    have htrunc_err : (∫ x : R3, ‖F₀ x - trunc n x‖ ^ 2) < ε / 4 := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hn
    let M : ℝ := (n : ℝ) + 1
    have htrunc_norm (x : R3) : ‖trunc n x‖ ≤ M := by
      dsimp only [trunc, M]
      split_ifs with h
      · exact h.2
      · rw [norm_zero]; positivity
    have htrunc_zero {x : R3} (hx : M < ‖x‖) : trunc n x = 0 := by
      dsimp only [trunc, M] at hx ⊢
      rw [ite_eq_right (fun h => not_le_of_gt hx h.1)]
    have htrunc_int : Integrable (trunc n) volume := by
      let K := Metric.closedBall (0 : R3) M
      have hdom : Integrable (K.indicator fun _ : R3 => M) volume :=
        (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
          (integrableOn_const measure_closedBall_lt_top.ne)
      refine hdom.mono' (htrunc_sm n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]; exact htrunc_norm x
      · have hgt : M < ‖x‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
        rw [indicator_of_notMem hx, htrunc_zero hgt, norm_zero]
    let gseq (k : ℕ) : R3 → R3 :=
      (shellMollBump k).normed volume ⋆[lsmul ℝ ℝ, volume] trunc n
    have hg_cont (k : ℕ) : Continuous (gseq k) :=
      ((shellMollBump k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        ((shellMollBump k).contDiff_normed (n := 1)) htrunc_int.locallyIntegrable).continuous
    have hg_out (k : ℕ) {x : R3} (hx : M + 1 < ‖x‖) : gseq k x = 0 := by
      have hκ_rad : (shellMollBump k).rOut ≤ 1 := by
        change ((k : ℝ) + 1)⁻¹ ≤ 1
        exact inv_le_one_of_one_le₀ (by linarith)
      have hconst (y : R3) (hy : y ∈ Metric.ball x (shellMollBump k).rOut) :
          trunc n y = trunc n x := by
        rw [htrunc_zero (by linarith : M < ‖x‖)]
        apply htrunc_zero
        have hy' : ‖x - y‖ < (shellMollBump k).rOut := by
          simpa [Metric.mem_ball, dist_comm y x, dist_eq_norm] using hy
        linarith [norm_sub_norm_le x y]
      exact (ContDiffBump.normed_convolution_eq_right (φ := shellMollBump k) (μ := volume) hconst).trans
        (htrunc_zero (by linarith))
    have hg_cs (k : ℕ) : HasCompactSupport (gseq k) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (M + 1)) ?_
      intro x hx
      by_contra hnot
      have hgt : M + 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
      exact hx (hg_out k hgt)
    have hg_norm (k : ℕ) (x : R3) : ‖gseq k x‖ ≤ M := by
      dsimp only [gseq]
      rw [convolution_def]
      calc
        ‖∫ y, (shellMollBump k).normed volume y • trunc n (x - y)‖
          ≤ ∫ y, ‖(shellMollBump k).normed volume y • trunc n (x - y)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, (shellMollBump k).normed volume y * M := by
            have hκi := (shellMollBump k).integrable_normed (μ := volume)
            have hLHS_int : Integrable (fun y => ‖(shellMollBump k).normed volume y • trunc n (x - y)‖) volume := by
              refine (hκi.mul_const M).mono' ?_ (ae_of_all _ fun y => ?_)
              · exact (hκi.aestronglyMeasurable.smul
                  ((htrunc_sm n).comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable).norm
              · rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul,
                  Real.norm_of_nonneg ((shellMollBump k).nonneg_normed y)]
                exact mul_le_mul_of_nonneg_left (htrunc_norm _) ((shellMollBump k).nonneg_normed y)
            refine integral_mono hLHS_int (hκi.mul_const M) fun y => ?_
            rw [norm_smul, Real.norm_of_nonneg ((shellMollBump k).nonneg_normed y)]
            exact mul_le_mul_of_nonneg_left (htrunc_norm _) ((shellMollBump k).nonneg_normed y)
        _ = M := by rw [integral_mul_const, (shellMollBump k).integral_normed, one_mul]
    have hg_ae : ∀ᵐ x ∂volume, Tendsto (fun k => gseq k x) atTop (𝓝 (trunc n x)) := by
      apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
        (φ := shellMollBump)
        (by simpa only [shellMollBump, one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) _
        htrunc_int.locallyIntegrable
      exact Eventually.of_forall fun k => by
        change ((k : ℝ) + 1)⁻¹ ≤ 2 * (2 * ((k : ℝ) + 1))⁻¹
        field_simp; exact le_rfl
    have hg_lim : Tendsto (fun k => ∫ x : R3, ‖trunc n x - gseq k x‖ ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : R3, (0 : ℝ) from by simp]
      let K := Metric.closedBall (0 : R3) (M + 1)
      have hdom : Integrable (K.indicator fun _ : R3 => (2 * M) ^ 2) volume :=
        (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
          (integrableOn_const measure_closedBall_lt_top.ne)
      refine tendsto_integral_of_dominated_convergence (K.indicator fun _ : R3 => (2 * M) ^ 2)
        (fun k => (((htrunc_sm n).sub (hg_cont k).stronglyMeasurable).norm.pow 2).aestronglyMeasurable)
        hdom (fun k => ae_of_all _ fun x => ?_) ?_
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx]
          have hle : ‖trunc n x - gseq k x‖ ≤ 2 * M :=
            (norm_sub_le _ _).trans (by linarith [htrunc_norm x, hg_norm k x])
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        · have hgt : M + 1 < ‖x‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
          rw [indicator_of_notMem hx, htrunc_zero (by linarith), hg_out k hgt, sub_self, norm_zero]
          norm_num
      · filter_upwards [hg_ae] with x hx
        simpa using (((tendsto_const_nhds (x := trunc n x)).sub hx).norm.pow 2)
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hg_lim (ε / 4) (by linarith)).exists
    have hg_err : (∫ x : R3, ‖trunc n x - gseq k x‖ ^ 2) < ε / 4 := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hk
    refine ⟨gseq k, hg_cont k, hg_cs k, ?_⟩
    have hint1 : Integrable (fun x : R3 => ‖F₀ x - trunc n x‖ ^ 2) volume := by
      refine hF₀_sq.mono' ((hF₀_sm.sub (htrunc_sm n)).norm.pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [trunc]
      split_ifs <;> simp
    have hint2 : Integrable (fun x : R3 => ‖trunc n x - gseq k x‖ ^ 2) volume := by
      let K := Metric.closedBall (0 : R3) (M + 1)
      have hdom : Integrable (K.indicator fun _ : R3 => (2 * M) ^ 2) volume :=
        (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
          (integrableOn_const measure_closedBall_lt_top.ne)
      refine hdom.mono'
        (((htrunc_sm n).sub (hg_cont k).stronglyMeasurable).norm.pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [htrunc_norm x, hg_norm k x])) 2
      · have hgt : M + 1 < ‖x‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
        rw [indicator_of_notMem hx, htrunc_zero (by linarith), hg_out k hgt, sub_self, norm_zero]
        norm_num
    have hintF : Integrable (fun x : R3 => ‖F₀ x - gseq k x‖ ^ 2) volume := by
      refine ((hint1.const_mul 2).add (hint2.const_mul 2)).mono'
        (((hF₀_sm.sub (hg_cont k).stronglyMeasurable).norm.pow 2).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖F₀ x - gseq k x‖ ≤ ‖F₀ x - trunc n x‖ + ‖trunc n x - gseq k x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      nlinarith [sq_nonneg (‖F₀ x - trunc n x‖ - ‖trunc n x - gseq k x‖),
        pow_le_pow_left₀ (norm_nonneg _) htri 2]
    have hcongr : (∫ x : R3, ‖F x - gseq k x‖ ^ 2) = ∫ x : R3, ‖F₀ x - gseq k x‖ ^ 2 :=
      integral_congr_ae (hF₀_ae.mono fun x hx => by dsimp only; rw [hx])
    rw [hcongr]
    have hle : (∫ x : R3, ‖F₀ x - gseq k x‖ ^ 2) ≤
        2 * (∫ x : R3, ‖F₀ x - trunc n x‖ ^ 2) + 2 * (∫ x : R3, ‖trunc n x - gseq k x‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint1.const_mul 2) (hint2.const_mul 2)]
      refine integral_mono hintF ((hint1.const_mul 2).add (hint2.const_mul 2)) fun x => ?_
      have htri : ‖F₀ x - gseq k x‖ ≤ ‖F₀ x - trunc n x‖ + ‖trunc n x - gseq k x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      nlinarith [sq_nonneg (‖F₀ x - trunc n x‖ - ‖trunc n x - gseq k x‖),
        pow_le_pow_left₀ (norm_nonneg _) htri 2]
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg_cont, hg_cs, hg_err⟩ := happrox (ε / 12) (by positivity)
  have hg_uc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  obtain ⟨R, _, hR_supp⟩ := hg_cs.isBounded.subset_closedBall_lt 0 (0 : R3)
  let V : ℝ := volume.real (Metric.closedBall (0 : R3) (R + 1))
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  let δ : ℝ := Real.sqrt ((ε / 6) / (V + 1))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  rw [Metric.uniformContinuous_iff] at hg_uc
  obtain ⟨η, hη_pos, hη⟩ := hg_uc δ hδ_pos
  refine Metric.eventually_nhds_iff.mpr ⟨min η 1, lt_min hη_pos zero_lt_one, fun {z} hz => ?_⟩
  rw [dist_zero_right] at hz
  have hz_η : ‖z‖ < η := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_1 : ‖z‖ < 1 := lt_of_lt_of_le hz (min_le_right _ _)
  have hg_mem : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable]
    exact (hg_cont.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_norm_sq hg_cs)
  have hFg_int : Integrable (fun x : R3 => ‖F x - g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hF.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable)).mp (hF.sub hg_mem)
  have hFg_shift_int : Integrable (fun x : R3 => ‖F (x - z) - g (x - z)‖ ^ 2) volume :=
    hFg_int.comp_sub_right z
  have hgg_int : Integrable (fun x : R3 => ‖g (x - z) - g x‖ ^ 2) volume :=
    (((hg_cont.comp (continuous_id.sub continuous_const)).sub hg_cont).norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq ((hg_cs.comp_homeomorph (Homeomorph.subRight z)).sub hg_cs))
  have hFF_int : Integrable (fun x : R3 => ‖F (x - z) - F x‖ ^ 2) volume := by
    have hF_shift : MemLp (fun x : R3 => F (x - z)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm
        (hF.aestronglyMeasurable.comp_quasiMeasurePreserving (measurePreserving_sub_right volume z).quasiMeasurePreserving)).mpr
        (hFsq.comp_sub_right z)
    exact (memLp_two_iff_integrable_sq_norm (hF_shift.aestronglyMeasurable.sub hF.aestronglyMeasurable)).mp (hF_shift.sub hF)
  have hFg_rev_int : Integrable (fun x : R3 => ‖g x - F x‖ ^ 2) volume :=
    hFg_int.congr (ae_of_all _ fun x => by dsimp only; rw [norm_sub_rev])
  have htri_int : (∫ x : R3, ‖F (x - z) - F x‖ ^ 2) ≤
      3 * (∫ x : R3, ‖F (x - z) - g (x - z)‖ ^ 2) +
      3 * (∫ x : R3, ‖g (x - z) - g x‖ ^ 2) +
      3 * (∫ x : R3, ‖g x - F x‖ ^ 2) := by
    have h12 : Integrable (fun x : R3 =>
        3 * ‖F (x - z) - g (x - z)‖ ^ 2 + 3 * ‖g (x - z) - g x‖ ^ 2) volume :=
      (hFg_shift_int.const_mul 3).add (hgg_int.const_mul 3)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hFg_shift_int.const_mul 3) (hgg_int.const_mul 3),
      ← integral_add h12 (hFg_rev_int.const_mul 3)]
    refine integral_mono hFF_int (h12.add (hFg_rev_int.const_mul 3)) fun x => ?_
    have h1 : ‖F (x - z) - F x‖ ≤ ‖F (x - z) - g (x - z)‖ + ‖g (x - z) - g x‖ + ‖g x - F x‖ := by
      have ha := norm_sub_le_norm_sub_add_norm_sub (F (x - z)) (g (x - z)) (F x)
      have hb := norm_sub_le_norm_sub_add_norm_sub (g (x - z)) (g x) (F x)
      linarith
    have h2 : ‖F (x - z) - F x‖ ^ 2 ≤
        (‖F (x - z) - g (x - z)‖ + ‖g (x - z) - g x‖ + ‖g x - F x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖F (x - z) - g (x - z)‖ - ‖g (x - z) - g x‖),
      sq_nonneg (‖F (x - z) - g (x - z)‖ - ‖g x - F x‖),
      sq_nonneg (‖g (x - z) - g x‖ - ‖g x - F x‖)]
  have hshift_eq : (∫ x : R3, ‖F (x - z) - g (x - z)‖ ^ 2) = ∫ x : R3, ‖F x - g x‖ ^ 2 :=
    integral_sub_right_eq_self (μ := volume) (fun x : R3 => ‖F x - g x‖ ^ 2) z
  have hrev_eq : (∫ x : R3, ‖g x - F x‖ ^ 2) = ∫ x : R3, ‖F x - g x‖ ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [norm_sub_rev])
  have hgg_bound : (∫ x : R3, ‖g (x - z) - g x‖ ^ 2) ≤ δ ^ 2 * V := by
    let K := Metric.closedBall (0 : R3) (R + 1)
    have hdom : Integrable (K.indicator fun _ : R3 => δ ^ 2) volume :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have hle : (∫ x : R3, ‖g (x - z) - g x‖ ^ 2) ≤ ∫ x : R3, K.indicator (fun _ => δ ^ 2) x := by
      refine integral_mono hgg_int hdom fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        have hlt : ‖g (x - z) - g x‖ < δ := by
          simpa [dist_eq_norm] using hη (show dist (x - z) x < η by simpa [dist_eq_norm])
        exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
      · rw [indicator_of_notMem hx]
        have hgt : R + 1 < ‖x‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
        have hg1 : g x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          not_le_of_gt (by linarith : R < ‖x‖) (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_supp h)
        have hg2 : g (x - z) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
          have hleR : ‖x - z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR_supp h
          linarith [norm_sub_norm_le x z]
        simp [hg1, hg2]
    refine hle.trans_eq ?_
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
      mul_comm]
  have hδV : δ ^ 2 * V < ε / 6 := by
    rw [Real.sq_sqrt (by positivity)]
    have h1 : V / (V + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    calc
      (ε / 6) / (V + 1) * V = (ε / 6) * (V / (V + 1)) := by ring
      _ < (ε / 6) * 1 := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε / 6 := mul_one _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  rw [hshift_eq, hrev_eq] at htri_int
  linarith

/-- Weak product rule for multiplying a function with a weak gradient by a compact `C¹` cutoff. -/
private lemma weakGradientOn_mul_cutoff {W : R3 → ℝ} {F : R3 → R3} {χ : R3 → ℝ}
    (hWc : Continuous W) (hWweak : WeakGradientOn W F univ)
    (hχc : ContDiff ℝ 1 χ) (hχcs : HasCompactSupport χ) :
    WeakGradientOn (fun y => χ y * W y) (fun y => χ y • F y + W y • ∇ χ y) univ := by
  have hF_aesm : AEStronglyMeasurable F ν := by
    simpa only [Measure.restrict_univ] using hWweak.1
  have hgradχ_cont : Continuous (∇ χ) := OneSided.S.gradient_continuous hχc
  refine ⟨?_, fun f hf hcs _ j => ?_⟩
  · rw [Measure.restrict_univ]
    exact (hχc.continuous.aestronglyMeasurable.smul hF_aesm).add
      (hWc.aestronglyMeasurable.smul hgradχ_cont.aestronglyMeasurable)
  · rw [Measure.restrict_univ]
    have hprod_c1 : ContDiff ℝ 1 (fun y => χ y * f y) := hχc.mul hf
    have hprod_cs : HasCompactSupport (fun y => χ y * f y) := hχcs.mul_right
    have hw := hWweak.2 (fun y => χ y * f y) hprod_c1 hprod_cs (subset_univ _) j
    rw [Measure.restrict_univ] at hw
    have hgrad_prod (y : R3) :
        (∇ (fun z => χ z * f z) y).ofLp j = χ y * (∇ f y).ofLp j + f y * (∇ χ y).ofLp j := by
      have hg := OneSided.S.gradient_mul_of_differentiableAt
        (hχc.differentiable one_ne_zero y) (hf.differentiable one_ne_zero y)
      rw [hg]; simp
    have hI_Wχ : Integrable (fun y => W y * (f y * (∇ χ y).ofLp j)) ν := by
      have hcont : Continuous (fun y => W y * (f y * (∇ χ y).ofLp j)) :=
        hWc.mul (hf.continuous.mul ((continuous_coord j).comp hgradχ_cont))
      have hsupp : HasCompactSupport (fun y => W y * (f y * (∇ χ y).ofLp j)) :=
        (hcs.mul_right).mul_left
      exact C0.Z.integrable_raw_iff.mpr (hcont.integrable_of_hasCompactSupport hsupp)
    have hI_chiW_df : Integrable (fun y => (χ y * W y) * (∇ f y).ofLp j) ν := by
      have hcont : Continuous (fun y => (χ y * W y) * (∇ f y).ofLp j) :=
        (hχc.continuous.mul hWc).mul ((continuous_coord j).comp (OneSided.S.gradient_continuous hf))
      have hsupp : HasCompactSupport (fun y => (χ y * W y) * (∇ f y).ofLp j) :=
        (hχcs.mul_right).mul_right
      exact C0.Z.integrable_raw_iff.mpr (hcont.integrable_of_hasCompactSupport hsupp)
    have hI_lhs : Integrable (fun y => (χ y • F y + W y • ∇ χ y).ofLp j * f y) ν := by
      have heq : (fun y => (χ y • F y + W y • ∇ χ y).ofLp j * f y) =
          fun y => (F y).ofLp j * (χ y * f y) + W y * (f y * (∇ χ y).ofLp j) := by
        funext y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [heq]
      exact hw.2.1.add hI_Wχ
    refine ⟨hI_chiW_df, hI_lhs, ?_⟩
    have heq1 : (fun y => (χ y • F y + W y • ∇ χ y).ofLp j * f y) =
        fun y => (F y).ofLp j * (χ y * f y) + W y * (f y * (∇ χ y).ofLp j) := by
      funext y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have heq2 : (fun y => W y * (∇ (fun z => χ z * f z) y).ofLp j) =
        fun y => (χ y * W y) * (∇ f y).ofLp j + W y * (f y * (∇ χ y).ofLp j) := by
      funext y; rw [hgrad_prod y]; ring
    rw [heq1, integral_add hw.2.1 hI_Wχ, hw.2.2, heq2, integral_add hI_chiW_df hI_Wχ]
    ring

/-- Pointwise inner-product convergence in `L²(ν)` from `L²(ν)` convergence of the second factor. -/
private lemma tendsto_integral_inner_of_L2 {G : R3 → R3} {Fseq : ℕ → R3 → R3} {F : R3 → R3}
    (hG : MemLp G 2 ν) (hF : MemLp F 2 ν) (hFseq : ∀ n, MemLp (Fseq n) 2 ν)
    (hL2 : Tendsto (fun n => ∫ x : R3, ‖Fseq n x - F x‖ ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : R3, inner ℝ (G x) (Fseq n x) ∂ν) atTop
      (𝓝 (∫ x : R3, inner ℝ (G x) (F x) ∂ν)) := by
  have hGsq : Integrable (fun x : R3 => ‖G x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  have hGF : Integrable (fun x : R3 => inner ℝ (G x) (F x)) ν := memLp_two_integrable_inner hG hF
  have hGFn (n : ℕ) : Integrable (fun x : R3 => inner ℝ (G x) (Fseq n x)) ν :=
    memLp_two_integrable_inner hG (hFseq n)
  have hDsq (n : ℕ) : Integrable (fun x : R3 => ‖Fseq n x - F x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm ((hFseq n).aestronglyMeasurable.sub hF.aestronglyMeasurable)).mp ((hFseq n).sub hF)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := (∫ x : R3, ‖G x‖ ^ 2 ∂ν) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∫ x : R3, ‖G x‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    dsimp [M]; linarith
  let t : ℝ := ε / (2 * M)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hev := Metric.tendsto_nhds.mp hL2 (t * (ε / 2)) (by positivity)
  filter_upwards [hev] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hn
  rw [Real.dist_eq, ← integral_sub (hGFn n) hGF]
  have hsub_eq : (fun x : R3 => inner ℝ (G x) (Fseq n x) - inner ℝ (G x) (F x)) =
      fun x => inner ℝ (G x) (Fseq n x - F x) := by
    funext x; rw [inner_sub_right]
  rw [hsub_eq]
  have hbound : |∫ x : R3, inner ℝ (G x) (Fseq n x - F x) ∂ν| ≤
      t * (∫ x : R3, ‖G x‖ ^ 2 ∂ν) + t⁻¹ * (∫ x : R3, ‖Fseq n x - F x‖ ^ 2 ∂ν) := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hGsq.const_mul t) ((hDsq n).const_mul t⁻¹)]
    refine integral_mono (memLp_two_integrable_inner hG ((hFseq n).sub hF)).abs
      ((hGsq.const_mul t).add ((hDsq n).const_mul t⁻¹)) fun x => ?_
    have hcs := abs_real_inner_le_norm (G x) (Fseq n x - F x)
    have ham : ‖G x‖ * ‖Fseq n x - F x‖ ≤ t * ‖G x‖ ^ 2 + t⁻¹ * ‖Fseq n x - F x‖ ^ 2 := by
      have hsq : 0 ≤ (t * ‖G x‖ - ‖Fseq n x - F x‖) ^ 2 := sq_nonneg _
      have hmul : 2 * t * (‖G x‖ * ‖Fseq n x - F x‖) ≤ t ^ 2 * ‖G x‖ ^ 2 + ‖Fseq n x - F x‖ ^ 2 := by
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * t)
      have h1 : 2 * t * (‖G x‖ * ‖Fseq n x - F x‖) / (2 * t) = ‖G x‖ * ‖Fseq n x - F x‖ := by
        field_simp [ht_pos.ne']
      have h2 : (t ^ 2 * ‖G x‖ ^ 2 + ‖Fseq n x - F x‖ ^ 2) / (2 * t) ≤
          t * ‖G x‖ ^ 2 + t⁻¹ * ‖Fseq n x - F x‖ ^ 2 := by
        rw [add_div]
        have ha : t ^ 2 * ‖G x‖ ^ 2 / (2 * t) = (t / 2) * ‖G x‖ ^ 2 := by field_simp [ht_pos.ne']
        have hb : ‖Fseq n x - F x‖ ^ 2 / (2 * t) = (t⁻¹ / 2) * ‖Fseq n x - F x‖ ^ 2 := by
          field_simp [ht_pos.ne']
        rw [ha, hb]
        nlinarith [sq_nonneg ‖G x‖, sq_nonneg ‖Fseq n x - F x‖, ht_pos, inv_pos.mpr ht_pos]
      linarith
    exact hcs.trans ham
  have h1 : t * (∫ x : R3, ‖G x‖ ^ 2 ∂ν) < ε / 2 := by
    have hlt : (∫ x : R3, ‖G x‖ ^ 2 ∂ν) < M := by dsimp [M]; linarith
    calc
      t * (∫ x : R3, ‖G x‖ ^ 2 ∂ν) < t * M := mul_lt_mul_of_pos_left hlt ht_pos
      _ = ε / 2 := by dsimp [t]; field_simp [hM_pos.ne']
  have h2 : t⁻¹ * (∫ x : R3, ‖Fseq n x - F x‖ ^ 2 ∂ν) < ε / 2 := by
    calc
      t⁻¹ * (∫ x : R3, ‖Fseq n x - F x‖ ^ 2 ∂ν) < t⁻¹ * (t * (ε / 2)) :=
        mul_lt_mul_of_pos_left hn (inv_pos.mpr ht_pos)
      _ = ε / 2 := by field_simp [ht_pos.ne']
  linarith

/-- Elementary Jensen inequality for a nonnegative weight integrating to `1`. -/
private lemma sq_integral_mul_le_integral_mul_sq {κ u : R3 → ℝ}
    (hκ_nn : ∀ y, 0 ≤ κ y) (hκ_int : Integrable κ volume) (hκ_one : (∫ y, κ y) = 1)
    (hκu : Integrable (fun y => κ y * u y) volume)
    (hκu2 : Integrable (fun y => κ y * u y ^ 2) volume) :
    (∫ y, κ y * u y) ^ 2 ≤ ∫ y, κ y * u y ^ 2 := by
  let a : ℝ := ∫ y, κ y * u y
  have hnn : 0 ≤ ∫ y, κ y * (u y - a) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hκ_nn y) (sq_nonneg _)
  have hexp : (∫ y, κ y * (u y - a) ^ 2) = (∫ y, κ y * u y ^ 2) - a ^ 2 := by
    have heq : (fun y => κ y * (u y - a) ^ 2) =
        fun y => κ y * u y ^ 2 - (2 * a) * (κ y * u y) + a ^ 2 * κ y := by
      funext y; ring
    have hsub : Integrable (fun y => κ y * u y ^ 2 - (2 * a) * (κ y * u y)) volume :=
      hκu2.sub (hκu.const_mul (2 * a))
    rw [heq, integral_add hsub (hκ_int.const_mul (a ^ 2)),
      integral_sub hκu2 (hκu.const_mul (2 * a)), integral_const_mul, integral_const_mul, hκ_one]
    change (∫ y, κ y * u y ^ 2) - 2 * a * a + a ^ 2 * 1 = _
    ring
  linarith

/-- Extension of `SourcePair` from `C_c¹` tests to compactly supported continuous functions with
compactly supported `L²` weak gradient, via smooth mollification. -/
private lemma sourcePair_of_compact_weak {μ : FiniteSource} {G : R3 → R3} (hG : MemLp G 2 ν)
    (hcomp : ∀ f : R3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → SourcePair μ G f (∇ f))
    {W : R3 → ℝ} {F : R3 → R3} (hWc : Continuous W) (hWcs : HasCompactSupport W)
    (hWweak : WeakGradientOn W F univ) (hF2 : MemLp F 2 ν) (hFcs : HasCompactSupport F) :
    SourcePair μ G W F := by
  have : IsFiniteMeasure μ.pos := μ.pos_finite
  have : IsFiniteMeasure μ.neg := μ.neg_finite
  have hc3 : (0 : ℝ) < c ^ 3 := pow_pos c_pos 3
  have hW_int_vol : Integrable W volume := hWc.integrable_of_hasCompactSupport hWcs
  have hF2_vol : MemLp F 2 volume := memLp_two_raw_iff.mp hF2
  let F₀ : R3 → R3 := hF2_vol.aestronglyMeasurable.mk F
  have hF₀_sm : StronglyMeasurable F₀ := hF2_vol.aestronglyMeasurable.stronglyMeasurable_mk
  have hF₀_ae : F =ᵐ[volume] F₀ := hF2_vol.aestronglyMeasurable.ae_eq_mk
  have hF₀_sq : Integrable (fun x : R3 => ‖F₀ x‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm hF2_vol.aestronglyMeasurable).mp hF2_vol).congr
      (hF₀_ae.mono fun x hx => by dsimp only; rw [hx])
  have hF₀_mem : MemLp F₀ 2 volume :=
    (memLp_two_iff_integrable_sq_norm hF₀_sm.aestronglyMeasurable).mpr hF₀_sq
  have hF_int_vol : Integrable F volume := by
    have hFsq_vol : Integrable (fun x : R3 => ‖F x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hF2_vol.aestronglyMeasurable).mp hF2_vol
    have hdom : Integrable (fun x : R3 => (tsupport F).indicator (fun _ : R3 => (1 : ℝ)) x + ‖F x‖ ^ 2) volume :=
      ((integrable_indicator_iff (isClosed_tsupport F).measurableSet).mpr
        (integrableOn_const hFcs.measure_lt_top.ne)).add hFsq_vol
    refine hdom.mono' hF2_vol.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport F
    · rw [indicator_of_mem hx]
      nlinarith [sq_nonneg (‖F x‖ - 1)]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_add]
      exact sq_nonneg _
  have hF₀_int : Integrable F₀ volume := hF_int_vol.congr hF₀_ae
  obtain ⟨M_W, hMW⟩ := hWc.bounded_above_of_compact_support hWcs
  have hW_int_pos : Integrable W μ.pos :=
    (integrable_const M_W).mono' hWc.aestronglyMeasurable (ae_of_all _ hMW)
  have hW_int_neg : Integrable W μ.neg :=
    (integrable_const M_W).mono' hWc.aestronglyMeasurable (ae_of_all _ hMW)
  let κ (n : ℕ) : R3 → ℝ := (shellMollBump n).normed volume
  let w (n : ℕ) : R3 → ℝ := κ n ⋆[lsmul ℝ ℝ, volume] W
  have hw_c1 (n : ℕ) : ContDiff ℝ 1 (w n) :=
    (shellMollBump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (shellMollBump n).contDiff_normed hW_int_vol.locallyIntegrable
  have hw_cs (n : ℕ) : HasCompactSupport (w n) :=
    (shellMollBump n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hWcs
  have hw_bdd (n : ℕ) (x : R3) : ‖w n x‖ ≤ M_W := by
    dsimp only [w]
    rw [convolution_def]
    calc
      ‖∫ y, κ n y * W (x - y)‖ ≤ ∫ y, ‖κ n y * W (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, κ n y * M_W := by
          have hκi := (shellMollBump n).integrable_normed (μ := volume)
          have hint : Integrable (fun y => ‖κ n y * W (x - y)‖) volume := by
            refine (hκi.mul_const M_W).mono'
              ((hκi.aestronglyMeasurable.mul
                (hWc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).norm)
              (ae_of_all _ fun y => ?_)
            rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
              Real.norm_of_nonneg ((shellMollBump n).nonneg_normed y)]
            exact mul_le_mul_of_nonneg_left (hMW _) ((shellMollBump n).nonneg_normed y)
          refine integral_mono hint (hκi.mul_const M_W) fun y => ?_
          rw [norm_mul, Real.norm_of_nonneg ((shellMollBump n).nonneg_normed y)]
          exact mul_le_mul_of_nonneg_left (hMW _) ((shellMollBump n).nonneg_normed y)
      _ = M_W := by rw [integral_mul_const, (shellMollBump n).integral_normed, one_mul]
  have hw_pt_lim (x : R3) : Tendsto (fun n => w n x) atTop (𝓝 (W x)) := by
    have hW_uc := hWcs.uniformContinuous_of_continuous hWc
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.uniformContinuous_iff] at hW_uc
    obtain ⟨δ, hδ, hδ_spec⟩ := hW_uc (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hrad : ((n : ℝ) + 1)⁻¹ < δ := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [inv_lt_comm₀ hpos hδ]
      have : δ⁻¹ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      linarith
    have hκi := (shellMollBump n).integrable_normed (μ := volume)
    have hdiff_eq : w n x - W x = ∫ y, κ n y * (W (x - y) - W x) := by
      have h1 : Integrable (fun y => κ n y * W (x - y)) volume :=
        (hκi.mul_const M_W).mono'
          (hκi.aestronglyMeasurable.mul
            (hWc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun y => by
            rw [norm_mul, Real.norm_of_nonneg ((shellMollBump n).nonneg_normed y)]
            exact mul_le_mul_of_nonneg_left (hMW _) ((shellMollBump n).nonneg_normed y))
      have h2 : Integrable (fun y => κ n y * W x) volume := hκi.mul_const (W x)
      have hrew : (fun y => κ n y * (W (x - y) - W x)) = fun y => κ n y * W (x - y) - κ n y * W x := by
        funext y; ring
      rw [hrew, integral_sub h1 h2, integral_mul_const, (shellMollBump n).integral_normed, one_mul]
      rfl
    rw [Real.dist_eq, hdiff_eq]
    have hle : |∫ y, κ n y * (W (x - y) - W x)| ≤ ε / 2 := by
      have hint : Integrable (fun y => ‖κ n y * (W (x - y) - W x)‖) volume := by
        refine (hκi.mul_const (2 * M_W)).mono'
          ((hκi.aestronglyMeasurable.mul
            ((hWc.comp (continuous_const.sub continuous_id)).sub continuous_const).aestronglyMeasurable).norm)
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
          Real.norm_of_nonneg ((shellMollBump n).nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (by linarith [hMW (x - y), hMW x])) ((shellMollBump n).nonneg_normed y)
      calc
        |∫ y, κ n y * (W (x - y) - W x)| = ‖∫ y, κ n y * (W (x - y) - W x)‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ∫ y, ‖κ n y * (W (x - y) - W x)‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ y, κ n y * (ε / 2) := by
            refine integral_mono hint (hκi.mul_const (ε / 2)) fun y => ?_
            rw [norm_mul, Real.norm_of_nonneg ((shellMollBump n).nonneg_normed y)]
            by_cases hy : ‖y‖ < ((n : ℝ) + 1)⁻¹
            · have hdist : dist (x - y) x < δ := by
                simpa [dist_eq_norm] using hy.trans hrad
              have hlt := hδ_spec hdist
              rw [Real.dist_eq] at hlt
              exact mul_le_mul_of_nonneg_left hlt.le ((shellMollBump n).nonneg_normed y)
            · have hκ0 : κ n y = 0 := by
                dsimp only [κ]
                rw [ContDiffBump.normed_def, (shellMollBump n).zero_of_le_dist
                  (by simpa [shellMollBump, dist_zero_right] using le_of_not_gt hy), zero_div]
              change κ n y * |W (x - y) - W x| ≤ κ n y * (ε / 2)
              simp [hκ0]
        _ = ε / 2 := by rw [integral_mul_const, (shellMollBump n).integral_normed, one_mul]
    linarith
  have hgrad_eq (n : ℕ) (x : R3) : ∇ (w n) x = ∫ y : R3, κ n y • F₀ (x - y) := by
    have hκ_c1 : ContDiff ℝ 1 (κ n) := (shellMollBump n).contDiff_normed
    have hfd := (shellMollBump n).hasCompactSupport_normed.hasFDerivAt_convolution_left
      (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hκ_c1 hW_int_vol.locallyIntegrable x
    have hκ_cs : HasCompactSupport (κ n) := (shellMollBump n).hasCompactSupport_normed
    have hconvF₀_int : Integrable (fun y : R3 => κ n y • F₀ (x - y)) volume := by
      obtain ⟨Mκ, hMκ⟩ := hκ_c1.continuous.bounded_above_of_compact_support hκ_cs
      refine ((hF₀_int.comp_sub_left x).norm.const_mul Mκ).mono'
        (hκ_c1.continuous.aestronglyMeasurable.smul
          (hF₀_int.comp_sub_left x).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hMκ y) (norm_nonneg _)
    ext j
    have h1 : (∇ (w n) x).ofLp j = fderiv ℝ (w n) x (coordVector j) := by
      rw [← inner_coordVector, inner_gradient_left]
    have h2 : fderiv ℝ (w n) x (coordVector j) =
        ∫ y : R3, (fderiv ℝ (κ n) y (coordVector j)) * W (x - y) := by
      rw [hfd.fderiv, convolution_def]
      have hint_clm : Integrable (fun y : R3 => ((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL R3)
          (fderiv ℝ (κ n) y) (W (x - y))) volume := by
        have hcont : Continuous (fun y : R3 => ((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL R3)
            (fderiv ℝ (κ n) y) (W (x - y))) := by
          have hfun_eq : (fun y : R3 => ((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL R3)
              (fderiv ℝ (κ n) y) (W (x - y))) = fun y : R3 => W (x - y) • fderiv ℝ (κ n) y := by
            ext y v
            exact mul_comm _ _
          rw [hfun_eq]
          have h1 : Continuous (fderiv ℝ (κ n)) := hκ_c1.continuous_fderiv one_ne_zero
          fun_prop
        have hsupp : HasCompactSupport (fun y : R3 => ((lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL R3)
            (fderiv ℝ (κ n) y) (W (x - y))) := by
          refine (hκ_cs.fderiv ℝ).mono ?_
          intro y hy
          by_contra h0
          have hfd0 : fderiv ℝ (κ n) y = 0 := by
            have : y ∉ Function.support (fderiv ℝ (κ n)) := h0
            simpa using this
          exact hy (by simp [hfd0])
        exact hcont.integrable_of_hasCompactSupport hsupp
      rw [ContinuousLinearMap.integral_apply hint_clm (coordVector j)]
      rfl
    let ψ : R3 → ℝ := fun z => κ n (x - z)
    have hψ_c1 : ContDiff ℝ 1 ψ := hκ_c1.comp (contDiff_const.sub contDiff_id)
    have hψ_cs : HasCompactSupport ψ := hκ_cs.comp_homeomorph (Homeomorph.subLeft x)
    have hψ_grad (z : R3) : (∇ ψ z).ofLp j = -(fderiv ℝ (κ n) (x - z) (coordVector j)) := by
      have hfdψ : HasFDerivAt ψ (-(fderiv ℝ (κ n) (x - z))) z := by
        have hlin : HasFDerivAt (fun u : R3 => x - u) (-ContinuousLinearMap.id ℝ R3) z :=
          (((hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id z)).congr_of_eventuallyEq
            (.of_forall fun _ => rfl)).congr_fderiv (by simp)
        have hc := (hκ_c1.differentiable one_ne_zero (x - z)).hasFDerivAt.comp z hlin
        exact (hc.congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_fderiv (by simp)
      rw [← inner_coordVector, inner_gradient_left, hfdψ.fderiv]
      simp
    have h3 : (∫ y : R3, (fderiv ℝ (κ n) y (coordVector j)) * W (x - y)) =
        -(∫ z : R3, W z * (∇ ψ z).ofLp j) := by
      have hsub := integral_sub_left_eq_self (fun z : R3 => (fderiv ℝ (κ n) (x - z) (coordVector j)) * W z) volume x
      simp only [sub_sub_cancel] at hsub
      rw [hsub, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [hψ_grad z]; ring
    have hweak_vol : (∫ z : R3, (F z).ofLp j * ψ z) = -(∫ z : R3, W z * (∇ ψ z).ofLp j) := by
      have hw := (hWweak.2 ψ hψ_c1 hψ_cs (subset_univ _) j).2.2
      rw [Measure.restrict_univ, C0.Z.raw_integral, C0.Z.raw_integral, smul_eq_mul, smul_eq_mul,
        ← mul_neg] at hw
      exact mul_left_cancel₀ hc3.ne' hw
    have h4 : (∫ z : R3, (F z).ofLp j * ψ z) = ∫ y : R3, κ n y * (F₀ (x - y)).ofLp j := by
      have hcongr_z : (∫ z : R3, (F z).ofLp j * ψ z) = ∫ z : R3, (F₀ z).ofLp j * ψ z :=
        integral_congr_ae (hF₀_ae.mono fun z hz => by dsimp only; rw [hz])
      rw [hcongr_z]
      have hsub := integral_sub_left_eq_self (fun z : R3 => (F₀ z).ofLp j * κ n (x - z)) volume x
      simp only [sub_sub_cancel] at hsub
      rw [← hsub]
      refine integral_congr_ae (ae_of_all _ fun y => by ring)
    have h5 : (∫ y : R3, κ n y • F₀ (x - y)).ofLp j = ∫ y : R3, κ n y * (F₀ (x - y)).ofLp j := by
      rw [← inner_coordVector, real_inner_comm]
      have hcomm := (innerSL ℝ (coordVector j)).integral_comp_comm hconvF₀_int
      refine hcomm.symm.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
      simp only [innerSL_apply_apply, real_inner_smul_right]
      rw [real_inner_comm, inner_coordVector]
    rw [h1, h2, h3, ← hweak_vol, h4, ← h5]
  have hgrad_memLp (n : ℕ) : MemLp (∇ (w n)) 2 ν := by
    rw [memLp_two_raw_iff, memLp_two_iff_integrable_sq_norm (OneSided.S.gradient_continuous (hw_c1 n)).aestronglyMeasurable]
    exact ((OneSided.S.gradient_continuous (hw_c1 n)).norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (OneSided.S.gradient_compact (hw_cs n)))
  have hL2_vol : Tendsto (fun n => ∫ x : R3, ‖∇ (w n) x - F x‖ ^ 2) atTop (𝓝 0) := by
    have htrans := tendsto_integral_sq_sub_translate hF₀_mem
    rw [Metric.tendsto_nhds] at htrans ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp (htrans (ε / 2) (half_pos hε))
    obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hrad : ((n : ℝ) + 1)⁻¹ < δ := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [inv_lt_comm₀ hpos hδ]
      have : δ⁻¹ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      linarith
    have hκi := (shellMollBump n).integrable_normed (μ := volume)
    have hκ_c : Continuous (κ n) := ((shellMollBump n).contDiff_normed (μ := volume) (n := 1)).continuous
    obtain ⟨Mκ, hMκ⟩ := hκ_c.bounded_above_of_compact_support (shellMollBump n).hasCompactSupport_normed
    let Φ : R3 × R3 → ℝ := fun p => κ n p.2 * ‖F₀ (p.1 - p.2) - F₀ p.1‖ ^ 2
    have hΦ_meas : Measurable Φ :=
      (hκ_c.measurable.comp measurable_snd).mul
        (((hF₀_sm.measurable.comp (measurable_fst.sub measurable_snd)).sub
          (hF₀_sm.measurable.comp measurable_fst)).norm.pow_const 2)
    have hΦ_int : Integrable Φ (volume.prod volume) := by
      refine (integrable_prod_iff' hΦ_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y => ?_, ?_⟩
      · have hF₀_shift : MemLp (fun x : R3 => F₀ (x - y)) 2 volume :=
          (memLp_two_iff_integrable_sq_norm
            (hF₀_sm.comp_measurable (measurable_id.sub measurable_const)).aestronglyMeasurable).mpr
            (hF₀_sq.comp_sub_right y)
        have hdiff_sq : Integrable (fun x : R3 => ‖F₀ (x - y) - F₀ x‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm (hF₀_shift.aestronglyMeasurable.sub hF₀_sm.aestronglyMeasurable)).mp
            (hF₀_shift.sub hF₀_mem)
        exact hdiff_sq.const_mul (κ n y)
      · have hconst_int : Integrable (fun y : R3 => κ n y * (4 * ∫ x : R3, ‖F₀ x‖ ^ 2)) volume :=
          hκi.mul_const _
        refine hconst_int.mono' (hΦ_meas.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable)
          (ae_of_all _ fun y => ?_)
        have hnn : ∀ x : R3, 0 ≤ Φ (x, y) := fun x => mul_nonneg ((shellMollBump n).nonneg_normed y) (sq_nonneg _)
        have heq_n : (∫ x : R3, ‖Φ (x, y)‖) = κ n y * ∫ x : R3, ‖F₀ (x - y) - F₀ x‖ ^ 2 := by
          simp_rw [Real.norm_of_nonneg (hnn _), Φ, integral_const_mul]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq_n]
        refine mul_le_mul_of_nonneg_left ?_ ((shellMollBump n).nonneg_normed y)
        have h1 : Integrable (fun x : R3 => ‖F₀ (x - y)‖ ^ 2) volume := hF₀_sq.comp_sub_right y
        have h2 : Integrable (fun x : R3 => ‖F₀ (x - y) - F₀ x‖ ^ 2) volume := by
          have hF₀_shift : MemLp (fun x : R3 => F₀ (x - y)) 2 volume :=
            (memLp_two_iff_integrable_sq_norm
              (hF₀_sm.comp_measurable (measurable_id.sub measurable_const)).aestronglyMeasurable).mpr h1
          exact (memLp_two_iff_integrable_sq_norm (hF₀_shift.aestronglyMeasurable.sub hF₀_sm.aestronglyMeasurable)).mp
            (hF₀_shift.sub hF₀_mem)
        calc
          (∫ x : R3, ‖F₀ (x - y) - F₀ x‖ ^ 2)
            ≤ ∫ x : R3, (2 * ‖F₀ (x - y)‖ ^ 2 + 2 * ‖F₀ x‖ ^ 2) := by
              refine integral_mono h2 ((h1.const_mul 2).add (hF₀_sq.const_mul 2)) fun x => ?_
              have htri := norm_sub_le (F₀ (x - y)) (F₀ x)
              nlinarith [sq_nonneg (‖F₀ (x - y)‖ - ‖F₀ x‖), pow_le_pow_left₀ (norm_nonneg _) htri 2]
          _ = 4 * ∫ x : R3, ‖F₀ x‖ ^ 2 := by
              rw [integral_add (h1.const_mul 2) (hF₀_sq.const_mul 2), integral_const_mul,
                integral_const_mul, integral_sub_right_eq_self (μ := volume) (fun x : R3 => ‖F₀ x‖ ^ 2) y]
              ring
    have hpt_jensen (x : R3) : ‖∇ (w n) x - F₀ x‖ ^ 2 ≤ ∫ y : R3, Φ (x, y) := by
      have hconvF₀ : Integrable (fun y : R3 => κ n y • F₀ (x - y)) volume := by
        refine ((hF₀_int.comp_sub_left x).norm.const_mul Mκ).mono'
          (hκ_c.aestronglyMeasurable.smul (hF₀_int.comp_sub_left x).aestronglyMeasurable)
          (ae_of_all _ fun y => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hMκ y) (norm_nonneg _)
      have hdiff_int_eq : ∇ (w n) x - F₀ x = ∫ y : R3, κ n y • (F₀ (x - y) - F₀ x) := by
        rw [hgrad_eq n x]
        have hrew : (fun y : R3 => κ n y • (F₀ (x - y) - F₀ x)) =
            fun y => κ n y • F₀ (x - y) - κ n y • F₀ x := by
          funext y; rw [smul_sub]
        rw [hrew, integral_sub hconvF₀ (hκi.smul_const (F₀ x)), integral_smul_const,
          (shellMollBump n).integral_normed, one_smul]
      have hnorm_le : ‖∇ (w n) x - F₀ x‖ ≤ ∫ y : R3, κ n y * ‖F₀ (x - y) - F₀ x‖ := by
        rw [hdiff_int_eq]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg ((shellMollBump n).nonneg_normed y)]
      have hκu : Integrable (fun y : R3 => κ n y * ‖F₀ (x - y) - F₀ x‖) volume := by
        refine (hconvF₀.norm.add (hκi.mul_const ‖F₀ x‖)).mono'
          (hκ_c.aestronglyMeasurable.mul
            ((hF₀_sm.comp_measurable (measurable_const.sub measurable_id)).sub
              stronglyMeasurable_const).norm.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (mul_nonneg ((shellMollBump n).nonneg_normed y) (norm_nonneg _)),
          norm_smul, Real.norm_of_nonneg ((shellMollBump n).nonneg_normed y)]
        have htri := norm_sub_le (F₀ (x - y)) (F₀ x)
        have hnn : 0 ≤ κ n y := (shellMollBump n).nonneg_normed y
        nlinarith
      have hκu2 : Integrable (fun y : R3 => κ n y * ‖F₀ (x - y) - F₀ x‖ ^ 2) volume := by
        have h1 : Integrable (fun y : R3 => ‖F₀ (x - y)‖ ^ 2) volume := hF₀_sq.comp_sub_left x
        refine ((h1.const_mul (2 * Mκ)).add (hκi.mul_const (2 * ‖F₀ x‖ ^ 2))).mono'
          (hκ_c.aestronglyMeasurable.mul
            (((hF₀_sm.comp_measurable (measurable_const.sub measurable_id)).sub
              stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (mul_nonneg ((shellMollBump n).nonneg_normed y) (sq_nonneg _))]
        have htri := norm_sub_le (F₀ (x - y)) (F₀ x)
        have hsq : ‖F₀ (x - y) - F₀ x‖ ^ 2 ≤ 2 * ‖F₀ (x - y)‖ ^ 2 + 2 * ‖F₀ x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖F₀ (x - y)‖ - ‖F₀ x‖), pow_le_pow_left₀ (norm_nonneg _) htri 2]
        have hκle : κ n y ≤ Mκ :=
          (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMκ y)
        have hnn : 0 ≤ κ n y := (shellMollBump n).nonneg_normed y
        nlinarith [sq_nonneg ‖F₀ (x - y)‖]
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
        (sq_integral_mul_le_integral_mul_sq (shellMollBump n).nonneg_normed hκi
          (shellMollBump n).integral_normed hκu hκu2)
    have hL_congr : (∫ x : R3, ‖∇ (w n) x - F x‖ ^ 2) = ∫ x : R3, ‖∇ (w n) x - F₀ x‖ ^ 2 :=
      integral_congr_ae (hF₀_ae.mono fun x hx => by dsimp only; rw [hx])
    have hL_int : Integrable (fun x : R3 => ‖∇ (w n) x - F₀ x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm
        ((OneSided.S.gradient_continuous (hw_c1 n)).aestronglyMeasurable.sub
          hF₀_sm.aestronglyMeasurable)).mp ((memLp_two_raw_iff.mp (hgrad_memLp n)).sub hF₀_mem)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), hL_congr]
    calc
      (∫ x : R3, ‖∇ (w n) x - F₀ x‖ ^ 2)
        ≤ ∫ x : R3, ∫ y : R3, Φ (x, y) := integral_mono hL_int hΦ_int.integral_prod_left hpt_jensen
      _ = ∫ y : R3, ∫ x : R3, Φ (x, y) := integral_integral_swap hΦ_int
      _ = ∫ y : R3, κ n y * ∫ x : R3, ‖F₀ (x - y) - F₀ x‖ ^ 2 := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only [Φ]
          exact integral_const_mul _ _
      _ ≤ ∫ y : R3, κ n y * (ε / 2) := by
          refine integral_mono
            (hΦ_int.integral_prod_right.congr (ae_of_all _ fun y => by
              dsimp only [Φ]; exact integral_const_mul _ _))
            (hκi.mul_const (ε / 2)) fun y => ?_
          by_cases hy : ‖y‖ < ((n : ℝ) + 1)⁻¹
          · have hlt := hδ_spec (show dist y 0 < δ by simpa [dist_zero_right] using hy.trans hrad)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
            exact mul_le_mul_of_nonneg_left hlt.le ((shellMollBump n).nonneg_normed y)
          · have hκ0 : κ n y = 0 := by
              dsimp only [κ]
              rw [ContDiffBump.normed_def, (shellMollBump n).zero_of_le_dist
                (by simpa [shellMollBump, dist_zero_right] using le_of_not_gt hy), zero_div]
            change κ n y * (∫ x : R3, ‖F₀ (x - y) - F₀ x‖ ^ 2) ≤ κ n y * (ε / 2)
            simp [hκ0]
      _ = ε / 2 := by rw [integral_mul_const, (shellMollBump n).integral_normed, one_mul]
      _ < ε := half_lt_self hε
  have hL2_nu : Tendsto (fun n => ∫ x : R3, ‖∇ (w n) x - F x‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    have heq : (fun n => ∫ x : R3, ‖∇ (w n) x - F x‖ ^ 2 ∂ν) =
        fun n => c ^ 3 * ∫ x : R3, ‖∇ (w n) x - F x‖ ^ 2 := by
      funext n; rw [C0.Z.raw_integral, smul_eq_mul]
    rw [heq]
    simpa using hL2_vol.const_mul (c ^ 3)
  have hLHS_lim := tendsto_integral_inner_of_L2 hG hF2 hgrad_memLp hL2_nu
  have hpos_lim : Tendsto (fun n => ∫ y, w n y ∂μ.pos) atTop (𝓝 (∫ y, W y ∂μ.pos)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M_W)
      (fun n => (hw_c1 n).continuous.aestronglyMeasurable) (integrable_const M_W)
      (fun n => ae_of_all _ (hw_bdd n)) (ae_of_all _ hw_pt_lim)
  have hneg_lim : Tendsto (fun n => ∫ y, w n y ∂μ.neg) atTop (𝓝 (∫ y, W y ∂μ.neg)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M_W)
      (fun n => (hw_c1 n).continuous.aestronglyMeasurable) (integrable_const M_W)
      (fun n => ae_of_all _ (hw_bdd n)) (ae_of_all _ hw_pt_lim)
  have hpair_n (n : ℕ) : (∫ y, inner ℝ (G y) (∇ (w n) y) ∂ν) =
      3 * ((∫ y, w n y ∂μ.pos) - ∫ y, w n y ∂μ.neg) :=
    (hcomp (w n) (hw_c1 n) (hw_cs n)).2.2.2
  refine ⟨hW_int_pos, hW_int_neg, memLp_two_integrable_inner hG hF2, ?_⟩
  exact tendsto_nhds_unique (hLHS_lim.congr hpair_n) ((hpos_lim.sub hneg_lim).const_mul 3)

/-- Part 2 of Lemma 3: compact-to-decaying weak test extension for finite signed sources. -/
theorem t2L3_part2 :
    ∀ (μ : FiniteSource) (G : R3 → R3), MemLp G 2 ν →
      (∀ f : R3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → SourcePair μ G f (∇ f)) →
      ∀ (W : R3 → ℝ) (F : R3 → R3), DecayingTest W F → SourcePair μ G W F := by
  intro μ G hG hcomp W F hWF
  have : IsFiniteMeasure μ.pos := μ.pos_finite
  have : IsFiniteMeasure μ.neg := μ.neg_finite
  obtain ⟨hWc, _, hWweak, hF2, hFsq, C, hC_nn, hWdec⟩ := hWF
  have hW_bdd (y : R3) : ‖W y‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact (hWdec y).trans (div_le_self hC_nn (by linarith [norm_nonneg y]))
  have hW_int_pos : Integrable W μ.pos :=
    (integrable_const C).mono' hWc.aestronglyMeasurable (ae_of_all _ hW_bdd)
  have hW_int_neg : Integrable W μ.neg :=
    (integrable_const C).mono' hWc.aestronglyMeasurable (ae_of_all _ hW_bdd)
  -- Radial cutoffs `χ n y = radialBump (R_n⁻¹ • y)` with `R_n = n + 1`.
  let R (n : ℕ) : ℝ := (n : ℝ) + 1
  have hR_pos (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  let χ (n : ℕ) (y : R3) : ℝ := radialBump ((R n)⁻¹ • y)
  let Wn (n : ℕ) (y : R3) : ℝ := χ n y * W y
  let Fn (n : ℕ) (y : R3) : R3 := χ n y • F y + W y • ∇ (χ n) y
  have hb_c1 : ContDiff ℝ 1 (radialBump : R3 → ℝ) := radialBump.contDiff
  obtain ⟨A, hA⟩ := (OneSided.S.gradient_continuous hb_c1).bounded_above_of_compact_support
    (OneSided.S.gradient_compact radialBump.hasCompactSupport)
  have hA_nn : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hχ_c1 (n : ℕ) : ContDiff ℝ 1 (χ n) :=
    hb_c1.comp (contDiff_id.const_smul (R n)⁻¹)
  have hχ_Icc (n : ℕ) (y : R3) : χ n y ∈ Icc (0 : ℝ) 1 := ⟨radialBump.nonneg, radialBump.le_one⟩
  have hχ_one (n : ℕ) {y : R3} (hy : ‖y‖ ≤ R n) : χ n y = 1 := by
    apply radialBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le), ← div_eq_inv_mul]
    exact (div_le_one (hR_pos n)).mpr hy
  have hχ_zero (n : ℕ) {y : R3} (hy : 2 * R n ≤ ‖y‖) : χ n y = 0 := by
    apply radialBump.zero_of_le_dist
    change 2 ≤ dist ((R n)⁻¹ • y) 0
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le),
      ← div_eq_inv_mul]
    exact (le_div_iff₀ (hR_pos n)).mpr hy
  have hχ_cs (n : ℕ) : HasCompactSupport (χ n) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R n)) ?_
    intro y hy
    by_contra hnot
    exact hy (hχ_zero n (le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hnot)))
  have hχ_grad_bound (n : ℕ) (y : R3) : ‖∇ (χ n) y‖ ≤ A / R n := by
    have hin : HasFDerivAt (fun z : R3 => (R n)⁻¹ • z) ((R n)⁻¹ • ContinuousLinearMap.id ℝ R3) y :=
      (hasFDerivAt_id y).const_smul (R n)⁻¹
    have hfd := (hb_c1.differentiable one_ne_zero ((R n)⁻¹ • y)).hasFDerivAt.comp y hin
    have hgrad_eq : ∇ (χ n) y = (R n)⁻¹ • ∇ (radialBump : R3 → ℝ) ((R n)⁻¹ • y) := by
      apply HasGradientAt.gradient
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfd.congr_fderiv ?_
      ext v
      simp only [comp_apply, smul_apply, id_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply,
        inner_gradient_left, map_smul]
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hA _) (inv_nonneg.mpr (hR_pos n).le)
  have hχ_grad_zero_in (n : ℕ) {y : R3} (hy : ‖y‖ < R n) : ∇ (χ n) y = 0 := by
    have hev : χ n =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm (continuous_const (y := R n))).mem_nhds hy] with z hz
      exact hχ_one n hz.le
    rw [hev.gradient_eq, gradient_fun_const]
  have hχ_grad_zero_out (n : ℕ) {y : R3} (hy : 2 * R n < ‖y‖) : ∇ (χ n) y = 0 := by
    have hev : χ n =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt (continuous_const (y := 2 * R n)) continuous_norm).mem_nhds hy] with z hz
      exact hχ_zero n hz.le
    rw [hev.gradient_eq, gradient_fun_const]
  -- Apply `sourcePair_of_compact_weak` to each `(Wn n, Fn n)`.
  have hWgrad_cs (n : ℕ) : HasCompactSupport (fun y : R3 => W y • ∇ (χ n) y) :=
    HasCompactSupport.of_support_subset_isCompact (OneSided.S.gradient_compact (hχ_cs n))
      fun y hy => subset_tsupport _ fun h0 => by simp [h0] at hy
  have hWgrad_sq_int (n : ℕ) : Integrable (fun y : R3 => ‖W y • ∇ (χ n) y‖ ^ 2) volume :=
    ((hWc.smul (OneSided.S.gradient_continuous (hχ_c1 n))).norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hWgrad_cs n))
  have hFn_memLp (n : ℕ) : MemLp (Fn n) 2 ν := by
    have h1 : MemLp (fun y => χ n y • F y) 2 ν := by
      have h1m : AEStronglyMeasurable (fun y => χ n y • F y) ν :=
        (hχ_c1 n).continuous.aestronglyMeasurable.smul hF2.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm h1m]
      refine hFsq.mono' (h1m.norm.pow 2)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (hχ_Icc n y).1]
      exact pow_le_pow_left₀ (mul_nonneg (hχ_Icc n y).1 (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (hχ_Icc n y).2) 2
    have h2 : MemLp (fun y => W y • ∇ (χ n) y) 2 ν := by
      have hWgrad_cont : Continuous (fun y : R3 => W y • ∇ (χ n) y) := by
        have hgc := OneSided.S.gradient_continuous (hχ_c1 n)
        fun_prop
      rw [memLp_two_raw_iff, memLp_two_iff_integrable_sq_norm hWgrad_cont.aestronglyMeasurable]
      exact hWgrad_sq_int n
    exact h1.add h2
  have hFn_cs (n : ℕ) : HasCompactSupport (Fn n) :=
    (hχ_cs n).smul_right.add (hWgrad_cs n)
  have hpair_n (n : ℕ) : (∫ y, inner ℝ (G y) (Fn n y) ∂ν) =
      3 * ((∫ y, Wn n y ∂μ.pos) - ∫ y, Wn n y ∂μ.neg) :=
    (sourcePair_of_compact_weak hG hcomp ((hχ_c1 n).continuous.mul hWc) (hχ_cs n).mul_right
      (weakGradientOn_mul_cutoff hWc hWweak (hχ_c1 n) (hχ_cs n)) (hFn_memLp n) (hFn_cs n)).2.2.2
  -- Pass `n → ∞`: `Wn n → W` on `μ.pos, μ.neg` and `Fn n → F` in `L²(ν)`.
  have hWn_lim (y : R3) : Tendsto (fun n => Wn n y) atTop (𝓝 (W y)) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hle : ‖y‖ ≤ R n := by
      have : ‖y‖ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      dsimp [R]; linarith
    simp [Wn, hχ_one n hle]
  have hWn_bdd (n : ℕ) (y : R3) : ‖Wn n y‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_Icc n y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_Icc n y).2).trans (hW_bdd y)
  have hpos_lim : Tendsto (fun n => ∫ y, Wn n y ∂μ.pos) atTop (𝓝 (∫ y, W y ∂μ.pos)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => ((hχ_c1 n).continuous.mul hWc).aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ (hWn_bdd n)) (ae_of_all _ hWn_lim)
  have hneg_lim : Tendsto (fun n => ∫ y, Wn n y ∂μ.neg) atTop (𝓝 (∫ y, W y ∂μ.neg)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => ((hχ_c1 n).continuous.mul hWc).aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ (hWn_bdd n)) (ae_of_all _ hWn_lim)
  have hL2_part1 : Tendsto (fun n => ∫ y : R3, ‖(χ n y - 1) • F y‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : R3, (0 : ℝ) ∂ν from by simp]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖F y‖ ^ 2)
      (fun n => ((((hχ_c1 n).continuous.sub continuous_const).aestronglyMeasurable.smul hF2.aestronglyMeasurable).norm.pow 2))
      hFsq (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs]
      have h1 : |χ n y - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_Icc n y).1], by linarith [(hχ_Icc n y).2]⟩
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) h1) 2
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hle : ‖y‖ ≤ R n := by
        have : ‖y‖ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
        dsimp [R]; linarith
      simp [hχ_one n hle]
  have hL2_part2 : Tendsto (fun n => ∫ y : R3, ‖W y • ∇ (χ n) y‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n => 8 * (C * A) ^ 2 / R n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (R n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using h1.const_mul (8 * (C * A) ^ 2)
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hupper
    let K := Metric.closedBall (0 : R3) (2 * R n)
    have hK_vol : raw.space.real K = (2 * R n) ^ 3 := by
      have hc3_nn : 0 ≤ c ^ 3 := pow_nonneg c_pos.le 3
      have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
      have hR_nn : 0 ≤ R n := (hR_pos n).le
      rw [MeasureTheory.measureReal_def, Units.space, smul_apply, smul_eq_mul,
        Measure.addHaar_closedBall_eq_addHaar_ball, EuclideanSpace.volume_ball_fin_three,
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R n),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * R n) ^ 3),
        ← ENNReal.ofReal_mul hc3_nn,
        ENNReal.toReal_ofReal (by positivity), c_cubed]
      field_simp [Real.pi_ne_zero]
    have hdom : Integrable (K.indicator fun _ : R3 => (C * A) ^ 2 / (R n) ^ 4) ν :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (by
          rw [Units.space, smul_apply, smul_eq_mul]
          exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top).ne))
    have hint : Integrable (fun y : R3 => ‖W y • ∇ (χ n) y‖ ^ 2) ν :=
      C0.Z.integrable_raw_iff.mpr (hWgrad_sq_int n)
    have hle : (∫ y : R3, ‖W y • ∇ (χ n) y‖ ^ 2 ∂ν) ≤
        ∫ y : R3, K.indicator (fun _ : R3 => (C * A) ^ 2 / (R n) ^ 4) y ∂ν := by
      refine integral_mono hint hdom fun y => ?_
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy]
        by_cases hsmall : ‖y‖ < R n
        · rw [hχ_grad_zero_in n hsmall, smul_zero, norm_zero, zero_pow two_ne_zero]
          positivity
        · have hge : R n ≤ ‖y‖ := le_of_not_gt hsmall
          rw [norm_smul, Real.norm_eq_abs]
          have hWle : |W y| ≤ C / R n :=
            (hWdec y).trans (div_le_div_of_nonneg_left hC_nn (hR_pos n) (by linarith))
          have hprod : |W y| * ‖∇ (χ n) y‖ ≤ (C * A) / (R n) ^ 2 := by
            calc
              |W y| * ‖∇ (χ n) y‖ ≤ (C / R n) * (A / R n) :=
                mul_le_mul hWle (hχ_grad_bound n y) (norm_nonneg _) (by positivity)
              _ = (C * A) / (R n) ^ 2 := by rw [div_mul_div_comm, sq]
          calc
            (|W y| * ‖∇ (χ n) y‖) ^ 2 ≤ ((C * A) / (R n) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hprod 2
            _ = (C * A) ^ 2 / (R n) ^ 4 := by rw [div_pow, ← pow_mul]
      · rw [indicator_of_notMem hy]
        have hgt : 2 * R n < ‖y‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hy
        rw [hχ_grad_zero_out n hgt, smul_zero, norm_zero, zero_pow two_ne_zero]
    refine hle.trans_eq ?_
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
      hK_vol]
    have hRne : R n ≠ 0 := (hR_pos n).ne'
    field_simp [hRne]
    ring
  have hL2_tot : Tendsto (fun n => ∫ y : R3, ‖Fn n y - F y‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      (by simpa using (hL2_part1.const_mul 2).add (hL2_part2.const_mul 2))
    have h1 : Integrable (fun y : R3 => ‖(χ n y - 1) • F y‖ ^ 2) ν := by
      refine hFsq.mono' ((((hχ_c1 n).continuous.sub continuous_const).aestronglyMeasurable.smul hF2.aestronglyMeasurable).norm.pow 2)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs]
      have hle : |χ n y - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_Icc n y).1], by linarith [(hχ_Icc n y).2]⟩
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) hle) 2
    have h2 : Integrable (fun y : R3 => ‖W y • ∇ (χ n) y‖ ^ 2) ν :=
      C0.Z.integrable_raw_iff.mpr (hWgrad_sq_int n)
    have hD : Integrable (fun y : R3 => ‖Fn n y - F y‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm ((hFn_memLp n).aestronglyMeasurable.sub hF2.aestronglyMeasurable)).mp ((hFn_memLp n).sub hF2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
    refine integral_mono hD ((h1.const_mul 2).add (h2.const_mul 2)) fun y => ?_
    have heq : Fn n y - F y = (χ n y - 1) • F y + W y • ∇ (χ n) y := by
      dsimp only [Fn]; rw [sub_smul, one_smul]; abel
    rw [heq]
    have htri := norm_add_le ((χ n y - 1) • F y) (W y • ∇ (χ n) y)
    nlinarith [sq_nonneg (‖(χ n y - 1) • F y‖ - ‖W y • ∇ (χ n) y‖),
      pow_le_pow_left₀ (norm_nonneg _) htri 2]
  have hLHS_lim := tendsto_integral_inner_of_L2 hG hF2 hFn_memLp hL2_tot
  refine ⟨hW_int_pos, hW_int_neg, memLp_two_integrable_inner hG hF2, ?_⟩
  exact tendsto_nhds_unique (hLHS_lim.congr hpair_n) ((hpos_lim.sub hneg_lim).const_mul 3)

/-! ### Part 3: Probability shell potential, gradient, self-energy, pairing, Newton, and trace -/

lemma isProbabilityMeasure_shellMeasure (x : R3) (ε : ℝ) :
    IsProbabilityMeasure (shellMeasure x ε) := by
  unfold shellMeasure
  have hcont : Continuous (fun ω : Metric.sphere (0 : R3) 1 => x + ε • (ω : R3)) := by fun_prop
  exact ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- `shellGradient x ε` has raw squared `L²` integral equal to `3 / ε`. -/
private lemma shellGradient_energy (x : R3) {ε : ℝ} (hε : 0 < ε) :
    Integrates ν (fun y => ‖shellGradient x ε y‖ ^ 2) (3 / ε) := by
  have hmeas : Measurable (shellGradient x ε) := by
    unfold shellGradient
    refine Measurable.ite (measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable)
      (show Measurable ((fun p : R3 × R3 => coulombGradient p.1 p.2) ∘ fun y : R3 => (x, y)) from
        measurable_coulombGradient.comp (measurable_const.prodMk measurable_id))
      measurable_const
  have hnorm_sq (y : R3) :
      ‖shellGradient x ε y‖ ^ 2 = if ε < ‖y - x‖ then (‖y - x‖ ^ 4)⁻¹ else 0 := by
    unfold shellGradient
    split_ifs with hgt
    · have hne : y ≠ x := fun h => by subst h; simp at hgt; linarith
      have hd : 0 < ‖y - x‖ := hε.trans hgt
      unfold coulombGradient
      rw [ite_eq_right hne, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hd.le 3))]
      field_simp [hd.ne']
    · simp
  have hint_vol : Integrable (fun y : R3 => ‖shellGradient x ε y‖ ^ 2) volume := by
    let g : ℝ → ℝ := fun r => if ε < r then (r ^ 4)⁻¹ else 0
    have hrad : Integrable (fun u : R3 => g ‖u‖) volume := by
      rw [MeasureTheory.integrable_fun_norm_addHaar]
      have hdim : Module.finrank ℝ R3 - 1 = 2 := by simp
      rw [hdim]
      have h1 : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi ε) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) hε
      have h2 : Integrable ((Ioi ε).indicator fun r : ℝ => r ^ (-2 : ℝ)) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr h1
      refine h2.integrableOn.congr_fun (fun r hr => ?_) measurableSet_Ioi
      have hr0 : 0 < r := hr
      dsimp only [g]
      by_cases hgt : ε < r
      · rw [indicator_of_mem (show r ∈ Ioi ε from hgt), ite_eq_left hgt, smul_eq_mul,
          Real.rpow_neg hr0.le, Real.rpow_two]
        field_simp [hr0.ne']
      · rw [indicator_of_notMem (show r ∉ Ioi ε from hgt), ite_eq_right hgt, smul_zero]
    have hshift := hrad.comp_sub_right x
    refine hshift.congr (ae_of_all _ fun y => (hnorm_sq y).symm)
  have hint_nu : Integrable (fun y : R3 => ‖shellGradient x ε y‖ ^ 2) ν :=
    C0.Z.integrable_raw_iff.mpr hint_vol
  refine ⟨hint_nu, ?_⟩
  rw [C0.Z.raw_polar hint_nu x]
  have hcongr : EqOn
      (fun r : ℝ => 3 * r ^ 2 * ∫ ω : Metric.sphere (0 : R3) 1,
        ‖shellGradient x ε (x + r • (ω : R3))‖ ^ 2 ∂unitSphereMeasure)
      ((Ioi ε).indicator fun r : ℝ => 3 * r ^ (-2 : ℝ)) (Ioi (0 : ℝ)) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hnorm_pt (ω : Metric.sphere (0 : R3) 1) : ‖(x + r • (ω : R3)) - x‖ = r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ω, mul_one]
    simp_rw [hnorm_sq, hnorm_pt]
    by_cases hgt : ε < r
    · rw [ite_eq_left hgt, indicator_of_mem (show r ∈ Ioi ε from hgt), integral_const, probReal_univ,
        one_smul, Real.rpow_neg hr0.le, Real.rpow_two]
      field_simp [hr0.ne']
    · rw [ite_eq_right hgt, indicator_of_notMem (show r ∉ Ioi ε from hgt), integral_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioi,
    show Ioi (0 : ℝ) ∩ Ioi ε = Ioi ε by ext r; exact ⟨fun h => h.2, fun h => ⟨hε.trans h, h⟩⟩,
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hε]
  have hpow : ε ^ ((-2 : ℝ) + 1) = ε⁻¹ := by
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  rw [hpow]
  ring

/-- `shellPotential x ε` and `shellGradient x ε` form a `DecayingTest`. -/
private lemma shellPotential_decayingTest (x : R3) {ε : ℝ} (hε : 0 < ε) :
    DecayingTest (shellPotential x ε) (shellGradient x ε) := by
  have hcont : Continuous (shellPotential x ε) := by
    unfold shellPotential
    exact (continuous_const.max (continuous_id.sub continuous_const).norm).inv₀
      fun y => (lt_of_lt_of_le hε (le_max_left _ _)).ne'
  have hlip_glob : LipschitzWith (Real.toNNReal ((ε⁻¹) ^ 2)) (shellPotential x ε) := by
    intro y₁ y₂
    rw [edist_dist, edist_dist]
    have htr (y : R3) : shellPotential x ε y = truncKernel ε⁻¹ y x := by
      unfold shellPotential truncKernel
      rw [inv_inv, max_comm]
    rw [htr y₁, htr y₂, Real.dist_eq, dist_eq_norm]
    have hle := truncKernel_lipschitz (inv_pos.mpr hε) y₁ y₂ x
    calc
      ENNReal.ofReal |truncKernel ε⁻¹ y₁ x - truncKernel ε⁻¹ y₂ x|
        ≤ ENNReal.ofReal ((ε⁻¹) ^ 2 * ‖y₁ - y₂‖) := ENNReal.ofReal_le_ofReal hle
      _ = (Real.toNNReal ((ε⁻¹) ^ 2) : ℝ≥0∞) * ENNReal.ofReal ‖y₁ - y₂‖ := by
          rw [ENNReal.ofReal_mul (by positivity)]; rfl
  have hlocLip : LocalLipschitzOn (shellPotential x ε) univ :=
    fun y _ => ⟨univ, Real.toNNReal ((ε⁻¹) ^ 2), isOpen_univ, mem_univ y, subset_rfl,
      hlip_glob.lipschitzOnWith⟩
  have hgrad_meas : Measurable (shellGradient x ε) := by
    unfold shellGradient
    refine Measurable.ite (measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable)
      (show Measurable ((fun p : R3 × R3 => coulombGradient p.1 p.2) ∘ fun y : R3 => (x, y)) from
        measurable_coulombGradient.comp (measurable_const.prodMk measurable_id))
      measurable_const
  have hsphere_null : ν {y : R3 | ‖y - x‖ = ε} = 0 := by
    have hvol : (volume : Measure R3) {y : R3 | ‖y - x‖ = ε} = 0 := by
      have hsub : {y : R3 | ‖y - x‖ = ε} ⊆ Metric.closedBall x ε \ Metric.ball x ε := by
        intro y hy
        simp only [mem_ofPred_eq] at hy
        exact ⟨by simp [Metric.mem_closedBall, dist_eq_norm, hy],
          by simp [Metric.mem_ball, dist_eq_norm, hy]⟩
      refine measure_mono_null hsub ?_
      rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]
    rw [Units.space, smul_apply, hvol, smul_zero]
  have hline : LineGradientOn (shellPotential x ε) (shellGradient x ε) univ := by
    unfold LineGradientOn
    rw [Measure.restrict_univ]
    filter_upwards [compl_mem_ae_iff.mpr hsphere_null] with y hy j
    have hne_eps : ‖y - x‖ ≠ ε := hy
    rcases lt_or_gt_of_ne hne_eps with hlt | hgt
    · have hev : shellPotential x ε =ᶠ[𝓝 y] fun _ => ε⁻¹ := by
        filter_upwards [(isOpen_lt (by fun_prop : Continuous (fun z : R3 => ‖z - x‖))
          (continuous_const (y := ε))).mem_nhds hlt] with z hz
        unfold shellPotential
        rw [max_eq_left (le_of_lt hz)]
      have hfd : HasGradientAt (shellPotential x ε) 0 y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have h0 := (hasFDerivAt_const (𝕜 := ℝ) ε⁻¹ y).congr_of_eventuallyEq hev
        simpa using h0
      have hd := hasDerivAt_line_of_differentiableAt hfd.differentiableAt j
      rw [hfd.gradient] at hd
      have hg0 : shellGradient x ε y = 0 := by unfold shellGradient; rw [ite_eq_right (not_lt.mpr hlt.le)]
      rw [hg0]
      exact hd
    · have hyx : y ≠ x := fun h => by subst h; simp at hgt; linarith
      have hd_pos : 0 < ‖y - x‖ := hε.trans hgt
      have hev : shellPotential x ε =ᶠ[𝓝 y] fun z => ‖z - x‖⁻¹ := by
        filter_upwards [(isOpen_lt (continuous_const (y := ε))
          (by fun_prop : Continuous (fun z : R3 => ‖z - x‖))).mem_nhds hgt] with z hz
        unfold shellPotential
        rw [max_eq_right (le_of_lt hz)]
      have hnorm_fd : HasFDerivAt (fun z : R3 => ‖z - x‖)
          (innerSL ℝ (‖y - x‖⁻¹ • (y - x))) y := by
        have h1 := OneSided.S.hasFDerivAt_siteRadius hyx.symm
        have heq : (fun z : R3 => ‖x - z‖) = fun z => ‖z - x‖ := funext fun z => norm_sub_rev x z
        rw [heq, norm_sub_rev x y] at h1
        exact h1
      have hinv_fd : HasFDerivAt (fun z : R3 => ‖z - x‖⁻¹)
          (innerSL ℝ (coulombGradient x y)) y := by
        have hc := (hasDerivAt_inv hd_pos.ne').comp_hasFDerivAt y hnorm_fd
        refine hc.congr_fderiv ?_
        ext v
        unfold coulombGradient
        rw [ite_eq_right hyx]
        simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
        field_simp [hd_pos.ne']
      have hgrad : HasGradientAt (shellPotential x ε) (coulombGradient x y) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        exact hinv_fd.congr_of_eventuallyEq hev
      have hd := hasDerivAt_line_of_differentiableAt hgrad.differentiableAt j
      rw [hgrad.gradient] at hd
      have hg_eq : shellGradient x ε y = coulombGradient x y := by
        unfold shellGradient; rw [ite_eq_left hgt]
      rw [hg_eq]
      exact hd
  have hweak : WeakGradientOn (shellPotential x ε) (shellGradient x ε) univ :=
    weakGradientOn_of_lineGradientOn isOpen_univ hlocLip
      (by rw [Measure.restrict_univ]; exact hgrad_meas.aestronglyMeasurable) hline
  have hen := shellGradient_energy x hε
  have hmemLp : MemLp (shellGradient x ε) 2 ν :=
    (memLp_two_iff_integrable_sq_norm hgrad_meas.aestronglyMeasurable).mpr hen.1
  have hdec : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : R3, |shellPotential x ε y| ≤ C / (1 + ‖y‖) := by
    refine ⟨max ε⁻¹ 1 * (2 + ‖x‖), by positivity, fun y => ?_⟩
    have hnn : 0 ≤ shellPotential x ε y := inv_nonneg.mpr (le_trans hε.le (le_max_left _ _))
    rw [abs_of_nonneg hnn]
    by_cases hy : ‖y - x‖ ≤ 1
    · have h1y : 1 + ‖y‖ ≤ 2 + ‖x‖ := by
        have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - x) x
        linarith
      have hpot : shellPotential x ε y ≤ ε⁻¹ :=
        inv_anti₀ hε (le_max_left _ _)
      have h1 : ε⁻¹ ≤ max ε⁻¹ 1 := le_max_left _ _
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul (hpot.trans h1) h1y (by positivity) (by positivity)
    · have hgt : 1 < ‖y - x‖ := lt_of_not_ge hy
      have h1y : 1 + ‖y‖ ≤ (2 + ‖x‖) * ‖y - x‖ := by
        have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - x) x
        nlinarith [norm_nonneg x]
      have hpot : shellPotential x ε y ≤ ‖y - x‖⁻¹ :=
        inv_anti₀ (by linarith) (le_max_right _ _)
      have h1 : (1 : ℝ) ≤ max ε⁻¹ 1 := le_max_right _ _
      rw [le_div_iff₀ (by positivity)]
      calc
        shellPotential x ε y * (1 + ‖y‖) ≤ ‖y - x‖⁻¹ * ((2 + ‖x‖) * ‖y - x‖) :=
          mul_le_mul hpot h1y (by positivity) (by positivity)
        _ = 1 * (2 + ‖x‖) := by field_simp [(show (0 : ℝ) < ‖y - x‖ by linarith).ne']
        _ ≤ max ε⁻¹ 1 * (2 + ‖x‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
  exact ⟨hcont, hlocLip, hweak, hmemLp, hen.1, hdec⟩

/-- Compact `C¹` weak pairing of `shellGradient x ε` against `shellMeasure x ε`. -/
private lemma shell_compact_pairing (x : R3) {ε : ℝ} (hε : 0 < ε) (f : R3 → ℝ)
    (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) :
    SourcePair ⟨shellMeasure x ε, 0,
        have := isProbabilityMeasure_shellMeasure x ε; inferInstance, inferInstance⟩
      (shellGradient x ε) f (∇ f) := by
  have : IsProbabilityMeasure (shellMeasure x ε) := isProbabilityMeasure_shellMeasure x ε
  obtain ⟨M_f, hMf⟩ := hf.continuous.bounded_above_of_compact_support hcs
  have hf_int_shell : Integrable f (shellMeasure x ε) :=
    (integrable_const M_f).mono' hf.continuous.aestronglyMeasurable (ae_of_all _ hMf)
  have hdec_shell := shellPotential_decayingTest x hε
  have hgradf_cont : Continuous (∇ f) := OneSided.S.gradient_continuous hf
  have hgradf_cs : HasCompactSupport (∇ f) := OneSided.S.gradient_compact hcs
  have hgradf_memLp : MemLp (∇ f) 2 ν := by
    rw [memLp_two_raw_iff, memLp_two_iff_integrable_sq_norm hgradf_cont.aestronglyMeasurable]
    exact (hgradf_cont.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_norm_sq hgradf_cs)
  have hinner_int : Integrable (fun y : R3 => inner ℝ (shellGradient x ε y) (∇ f y)) ν :=
    memLp_two_integrable_inner hdec_shell.2.2.2.1 hgradf_memLp
  refine ⟨hf_int_shell, integrable_zero_measure, hinner_int, ?_⟩
  rw [integral_zero_measure, sub_zero]
  -- Evaluate via raw polar coordinates centered at `x`.
  rw [C0.Z.raw_polar hinner_int x]
  have hcongr_r : EqOn
      (fun r : ℝ => 3 * r ^ 2 * ∫ ω : Metric.sphere (0 : R3) 1,
        inner ℝ (shellGradient x ε (x + r • (ω : R3))) (∇ f (x + r • (ω : R3))) ∂unitSphereMeasure)
      ((Ioi ε).indicator fun r : ℝ =>
        (-3 : ℝ) * ∫ ω : Metric.sphere (0 : R3) 1,
          inner ℝ (ω : R3) (∇ f (x + r • (ω : R3))) ∂unitSphereMeasure) (Ioi (0 : ℝ)) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hnorm_pt (ω : Metric.sphere (0 : R3) 1) : ‖(x + r • (ω : R3)) - x‖ = r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ω, mul_one]
    by_cases hgt : ε < r
    · rw [indicator_of_mem (show r ∈ Ioi ε from hgt)]
      have hinner_pt (ω : Metric.sphere (0 : R3) 1) :
          inner ℝ (shellGradient x ε (x + r • (ω : R3))) (∇ f (x + r • (ω : R3))) =
            -(r ^ 2)⁻¹ * inner ℝ (ω : R3) (∇ f (x + r • (ω : R3))) := by
        unfold shellGradient
        rw [hnorm_pt ω, ite_eq_left hgt]
        have hne : x + r • (ω : R3) ≠ x := fun h => by
          have : r = 0 := by simpa [h] using (hnorm_pt ω).symm
          linarith
        unfold coulombGradient
        rw [ite_eq_right hne, hnorm_pt ω, add_sub_cancel_left, smul_smul, real_inner_smul_left]
        congr 1
        field_simp [hr0.ne']
      simp_rw [hinner_pt, integral_const_mul]
      field_simp [hr0.ne']
    · rw [indicator_of_notMem (show r ∉ Ioi ε from hgt)]
      have h0 (ω : Metric.sphere (0 : R3) 1) :
          inner ℝ (shellGradient x ε (x + r • (ω : R3))) (∇ f (x + r • (ω : R3))) = 0 := by
        unfold shellGradient
        rw [hnorm_pt ω, ite_eq_right hgt, inner_zero_left]
      simp [h0]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_r, setIntegral_indicator measurableSet_Ioi,
    show Ioi (0 : ℝ) ∩ Ioi ε = Ioi ε by ext r; exact ⟨fun h => h.2, fun h => ⟨hε.trans h, h⟩⟩,
    integral_const_mul]
  -- Pick `R > ε` with `tsupport f ⊆ Metric.ball x R`.
  obtain ⟨R₀, _, hR₀⟩ := hcs.isBounded.subset_closedBall_lt 0 x
  let R : ℝ := max R₀ ε + 1
  have hR_gt : ε < R := by dsimp [R]; linarith [le_max_right R₀ ε]
  have hf_zero_far {r : ℝ} (hr : R ≤ r) (ω : Metric.sphere (0 : R3) 1) :
      f (x + r • (ω : R3)) = 0 ∧ ∇ f (x + r • (ω : R3)) = 0 := by
    have hnot : x + r • (ω : R3) ∉ tsupport f := by
      intro hmem
      have hle := hR₀ hmem
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hε.le.trans (hR_gt.le.trans hr)), norm_eq_of_mem_sphere ω, mul_one] at hle
      dsimp only [R] at hr
      linarith [le_max_left R₀ ε]
    have hev : f =ᶠ[𝓝 (x + r • (ω : R3))] fun _ => (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, by rw [hev.gradient_eq, gradient_fun_const]⟩
  -- Fubini on `(volume.restrict (Ioi ε)).prod unitSphereMeasure`.
  obtain ⟨M_df, hMdf⟩ := hgradf_cont.bounded_above_of_compact_support hgradf_cs
  let Ψ : ℝ × Metric.sphere (0 : R3) 1 → ℝ := fun p => inner ℝ (p.2 : R3) (∇ f (x + p.1 • (p.2 : R3)))
  have hΨ_cont : Continuous Ψ :=
    continuous_subtype_val.comp continuous_snd |>.inner
      (hgradf_cont.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))))
  have hΨ_int : Integrable Ψ ((volume.restrict (Ioi ε)).prod unitSphereMeasure) := by
    let box : Set (ℝ × Metric.sphere (0 : R3) 1) := Ioc ε R ×ˢ univ
    have hbox_meas : MeasurableSet box := measurableSet_Ioc.prod MeasurableSet.univ
    have hbox_fin : ((volume.restrict (Ioi ε)).prod unitSphereMeasure) box < ⊤ := by
      rw [Measure.prod_prod, measure_univ, mul_one, Measure.restrict_apply measurableSet_Ioc]
      exact lt_of_le_of_lt (measure_mono inter_subset_left) measure_Ioc_lt_top
    have hdom : Integrable (box.indicator fun _ => M_df)
        ((volume.restrict (Ioi ε)).prod unitSphereMeasure) :=
      (integrable_indicator_iff hbox_meas).mpr (integrableOn_const hbox_fin.ne)
    refine hdom.mono' hΨ_cont.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p : ℝ × Metric.sphere (0 : R3) 1 ∂((volume.restrict (Ioi ε)).prod unitSphereMeasure),
        ε < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hmem] with p hp
    by_cases hle : p.1 ≤ R
    · rw [indicator_of_mem (show p ∈ box from ⟨⟨hp, hle⟩, mem_univ _⟩)]
      calc
        ‖Ψ p‖ ≤ ‖(p.2 : R3)‖ * ‖∇ f (x + p.1 • (p.2 : R3))‖ := norm_inner_le_norm _ _
        _ = ‖∇ f (x + p.1 • (p.2 : R3))‖ := by rw [norm_eq_of_mem_sphere p.2, one_mul]
        _ ≤ M_df := hMdf _
    · have hgtR : R < p.1 := lt_of_not_ge hle
      rw [indicator_of_notMem (show p ∉ box from fun h => hle h.1.2)]
      dsimp only [Ψ]
      rw [(hf_zero_far hgtR.le p.2).2, inner_zero_right, norm_zero]
  change (-3 : ℝ) * ∫ r in Ioi ε, ∫ ω : Metric.sphere (0 : R3) 1, Ψ (r, ω) ∂unitSphereMeasure = _
  rw [integral_integral_swap hΨ_int]
  have hrad_ftc (ω : Metric.sphere (0 : R3) 1) :
      (∫ r in Ioi ε, Ψ (r, ω)) = -f (x + ε • (ω : R3)) := by
    have hsplit : (∫ r in Ioi ε, Ψ (r, ω)) = ∫ r in Ioc ε R, Ψ (r, ω) := by
      rw [show Ioc ε R = Ioi ε ∩ Ioc ε R from (inter_eq_right.mpr Ioc_subset_Ioi_self).symm,
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      by_cases hle : r ≤ R
      · rw [indicator_of_mem (show r ∈ Ioc ε R from ⟨hr, hle⟩)]
      · rw [indicator_of_notMem (show r ∉ Ioc ε R from fun h => hle h.2)]
        dsimp only [Ψ]
        rw [(hf_zero_far (le_of_not_ge hle) ω).2, inner_zero_right]
    rw [hsplit, ← intervalIntegral.integral_of_le hR_gt.le]
    have hderiv (t : ℝ) (_ : t ∈ uIcc ε R) :
        HasDerivAt (fun s : ℝ => f (x + s • (ω : R3))) (Ψ (t, ω)) t := by
      have hγ : HasDerivAt (fun s : ℝ => x + s • (ω : R3)) (ω : R3) t :=
        (((hasDerivAt_const t x).add
          ((hasDerivAt_id t).smul_const (ω : R3))).congr_of_eventuallyEq
          (.of_forall fun _ => rfl)).congr_deriv (by simp)
      have hd := (hf.differentiable one_ne_zero (x + t • (ω : R3))).hasFDerivAt.comp_hasDerivAt t hγ
      refine hd.congr_deriv ?_
      rw [← inner_gradient_left, real_inner_comm]
    have hii : IntervalIntegrable (fun t : ℝ => Ψ (t, ω)) volume ε R :=
      (hΨ_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable ε R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii, (hf_zero_far le_rfl ω).1, zero_sub]
  simp_rw [hrad_ftc, integral_neg]
  have hmap : (∫ y, f y ∂shellMeasure x ε) = ∫ ω : Metric.sphere (0 : R3) 1, f (x + ε • (ω : R3)) ∂unitSphereMeasure := by
    unfold shellMeasure
    exact integral_map (by fun_prop : Continuous (fun ω : Metric.sphere (0 : R3) 1 => x + ε • (ω : R3))).measurable.aemeasurable
      hf.continuous.aestronglyMeasurable
  rw [hmap]
  ring

/-- Part 3a of Lemma 3: shell probability measure, decaying potential, self-energy `3 / ε`, and
weak pairing against every `DecayingTest`. -/
theorem t2L3_part3a :
    ∀ (x : R3) (ε : ℝ), 0 < ε →
      IsProbabilityMeasure (shellMeasure x ε) ∧
      DecayingTest (shellPotential x ε) (shellGradient x ε) ∧
      Integrates ν (fun y => ‖shellGradient x ε y‖ ^ 2) (3 / ε) ∧
      (∀ (W : R3 → ℝ) (F : R3 → R3), DecayingTest W F →
        Integrable W (shellMeasure x ε) ∧
        Integrates ν (fun y => inner ℝ (shellGradient x ε y) (F y))
          (3 * ∫ y, W y ∂shellMeasure x ε)) := by
  intro x ε hε
  have hprob := isProbabilityMeasure_shellMeasure x ε
  have hdec := shellPotential_decayingTest x hε
  have hen := shellGradient_energy x hε
  refine ⟨hprob, hdec, hen, fun W F hWF => ?_⟩
  have : IsProbabilityMeasure (shellMeasure x ε) := hprob
  let μ : FiniteSource := ⟨shellMeasure x ε, 0, inferInstance, inferInstance⟩
  have hpair := t2L3_part2 μ (shellGradient x ε) hdec.2.2.2.1
    (fun f hf hcs => shell_compact_pairing x hε f hf hcs) W F hWF
  refine ⟨hpair.1, hpair.2.2.1, ?_⟩
  simpa [μ] using hpair.2.2.2

/-- Part 3b of Lemma 3: disjoint shell Newton average (`2 * ε < ‖x - z‖`). -/
theorem t2L3_part3b :
    ∀ (x z : R3) (ε : ℝ), 0 < ε → 2 * ε < ‖x - z‖ →
      Integrates (shellMeasure x ε) (shellPotential z ε) (coulombKernel x z) := by
  intro x z ε hε hdist
  have : IsProbabilityMeasure (shellMeasure x ε) := isProbabilityMeasure_shellMeasure x ε
  have hcont : Continuous (shellPotential z ε) := (shellPotential_decayingTest z hε).1
  have hbdd (y : R3) : ‖shellPotential z ε y‖ ≤ ε⁻¹ := by
    unfold shellPotential
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (le_trans hε.le (le_max_left _ _)))]
    exact inv_anti₀ hε (le_max_left _ _)
  have hint : Integrable (shellPotential z ε) (shellMeasure x ε) :=
    (integrable_const ε⁻¹).mono' hcont.aestronglyMeasurable (ae_of_all _ hbdd)
  refine ⟨hint, ?_⟩
  unfold shellMeasure
  have hm : Measurable (fun ω : Metric.sphere (0 : R3) 1 => x + ε • (ω : R3)) :=
    (by fun_prop : Continuous (fun ω : Metric.sphere (0 : R3) 1 => x + ε • (ω : R3))).measurable
  rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  have hpt (ω : Metric.sphere (0 : R3) 1) :
      shellPotential z ε (x + ε • (ω : R3)) = ‖(z - x) - ε • (ω : R3)‖⁻¹ := by
    unfold shellPotential
    have hrev : ‖(x + ε • (ω : R3)) - z‖ = ‖(z - x) - ε • (ω : R3)‖ := by
      rw [← norm_neg]; congr 1; abel
    have hgt : ε ≤ ‖(x + ε • (ω : R3)) - z‖ := by
      rw [hrev]
      have htri := norm_sub_norm_le (z - x) (ε • (ω : R3))
      rw [norm_sub_rev z x, norm_smul, Real.norm_of_nonneg hε.le, norm_eq_of_mem_sphere ω, mul_one] at htri
      linarith
    rw [max_eq_right hgt, hrev]
  simp_rw [hpt]
  rw [newton_shell_potential (z - x) hε, norm_sub_rev z x, max_eq_left (by linarith)]
  rfl

/-- Part 3c of Lemma 3: continuous shell trace limit as `ε ↓ 0`. -/
theorem t2L3_part3c :
    ∀ (f : R3 → ℝ), Continuous f → ∀ x : R3,
      Tendsto (fun ε => ∫ y, f y ∂shellMeasure x ε) (𝓝[>] 0) (𝓝 (f x)) := by
  intro f hf x
  have hmap : ∀ ε : ℝ, (∫ y, f y ∂shellMeasure x ε) =
      ∫ ω : Metric.sphere (0 : R3) 1, f (x + ε • (ω : R3)) ∂unitSphereMeasure := by
    intro ε
    unfold shellMeasure
    exact integral_map (by fun_prop : Continuous (fun ω : Metric.sphere (0 : R3) 1 => x + ε • (ω : R3))).measurable.aemeasurable
      hf.aestronglyMeasurable
  simp_rw [hmap]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη, hη_spec⟩ := Metric.continuousAt_iff.mp hf.continuousAt (δ / 2) (half_pos hδ)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < η := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hη)] with ε h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hev] with ε ⟨hε0, hεη⟩
  have hcont_ω : Continuous (fun ω : Metric.sphere (0 : R3) 1 => f (x + ε • (ω : R3))) :=
    hf.comp (by fun_prop)
  have hint_ω : Integrable (fun ω : Metric.sphere (0 : R3) 1 => f (x + ε • (ω : R3))) unitSphereMeasure :=
    hcont_ω.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : (∫ ω : Metric.sphere (0 : R3) 1, f (x + ε • (ω : R3)) ∂unitSphereMeasure) - f x =
      ∫ ω : Metric.sphere (0 : R3) 1, (f (x + ε • (ω : R3)) - f x) ∂unitSphereMeasure := by
    rw [integral_sub hint_ω (integrable_const (f x)), integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq, hdiff]
  have hbound : |∫ ω : Metric.sphere (0 : R3) 1, (f (x + ε • (ω : R3)) - f x) ∂unitSphereMeasure| ≤
      δ / 2 := by
    calc
      |∫ ω : Metric.sphere (0 : R3) 1, (f (x + ε • (ω : R3)) - f x) ∂unitSphereMeasure|
        ≤ ∫ ω : Metric.sphere (0 : R3) 1, |f (x + ε • (ω : R3)) - f x| ∂unitSphereMeasure :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω : Metric.sphere (0 : R3) 1, (δ / 2) ∂unitSphereMeasure := by
          refine integral_mono (hint_ω.sub (integrable_const (f x))).abs (integrable_const _) fun ω => ?_
          have hdist : dist (x + ε • (ω : R3)) x < η := by
            simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg hε0.le, norm_eq_of_mem_sphere ω] using hεη
          simpa [Real.dist_eq] using (hη_spec hdist).le
      _ = δ / 2 := by rw [integral_const, probReal_univ, one_smul]
  linarith

end

end LiebOxford.Blueprint.T2.B
