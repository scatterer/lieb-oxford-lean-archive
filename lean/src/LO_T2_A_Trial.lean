import LO_T2_Statement
import LO_C0_Z_Price

/-!
# Lemma 1 (`T2L1Statement`) and Referee R2 Addendum (`T2L1PoolAddendum`)

Proves:
- `trialPoolAddendum : T2L1PoolAddendum` (referee recommendation R2: pooled background bounds
  `0 ≤ b₀ ≤ cap` and mass identity `∫ b₀ dν = ∫₀¹ f₀ (m - u)₊ du ≤ m`);
- `trial_of (h7 : L7Statement) (h9 : L9Statement) (h10 : L10Statement) : T2L1Statement`:
  - `C¹` pole extension of `siteTrial h x` with diagonal gradient `(1/2) h(x)^{-2/3} ∇h(x)`;
  - Tail gradient bound (1.3) obtained by passing `j → ∞` in `Z.l13`'s cutoff bounds;
  - Joint measurability of `∇(siteTrial h p.1) p.2`, `siteResidual`, `siteResidualGradient`;
  - `C¹` regularity, uniform decay, weak Poisson pairing, and Coulomb energy of `V_h` and
    `V_{b₀} = V_h - Q`;
  - Exact bulk self-energy identity and two-sided trial cost bound (1.4).
-/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ENNReal Gradient
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

namespace LiebOxford.Blueprint.T2.A

noncomputable section

local notation "ν" => Units.raw.space
local notation "du" => (volume.restrict (Ioo (0 : ℝ) 1))

/-- Referee R2 addendum to `T2L1Statement`: pooled background bounds `0 ≤ b₀ ≤ cap`
and mass identity `∫ b₀ dν = ∫₀¹ f₀(u) (m - u)₊ du ≤ m`. -/
def T2L1PoolAddendum : Prop :=
  ∀ {h : R3 → ℝ} {cap decay : ℝ}, TrialDensity h cap decay →
    (∀ y, raw.pool h y ∈ Icc 0 cap) ∧
    Integrates ν (raw.pool h) (∫ u, bulkLaw u * max (raw.mass h - u) 0 ∂du) ∧
    (∫ u, bulkLaw u * max (raw.mass h - u) 0 ∂du) ≤ raw.mass h

/-- Unconditional proof of referee R2 addendum `T2L1PoolAddendum` from `Z.l13`. -/
theorem trialPoolAddendum : T2L1PoolAddendum := by
  intro h cap decay ht
  obtain ⟨_, _, hbCap, _, _, _, hbOne, hbNorm, _⟩ := Z.l13 ht.positive
  have hbAbs : (fun y => |raw.pool h y|) = raw.pool h :=
    funext fun y => abs_of_nonneg (hbCap y).1
  have hbInt : Integrates ν (raw.pool h) (∫ u, bulkLaw u * max (raw.mass h - u) 0 ∂du) := by
    simpa only [hbAbs] using hbOne
  have hMassLe : (∫ u, bulkLaw u * max (raw.mass h - u) 0 ∂du) ≤ raw.mass h := by
    rw [← hbInt.2, ← hbAbs]
    exact hbNorm
  exact ⟨hbCap, hbInt, hMassLe⟩

private theorem siteTrial_mem_Icc {h : R3 → ℝ} {cap decay : ℝ}
    (hh : PositiveDensity h cap decay) (x y : R3) :
    siteTrial h x y ∈ Icc 0 ((3 / 2) * cap ^ (1 / 3 : ℝ)) := by
  by_cases hyx : y = x
  · subst hyx
    rw [siteTrial, ite_eq_left rfl]
    refine ⟨mul_nonneg (by norm_num) (Real.rpow_nonneg (hh.pos y).le _), ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hh.pos y).le (hh.bounded y) (by norm_num)) (by norm_num)
  · rw [siteTrial, ite_eq_right hyx]
    let d := ‖x - y‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
    have hM := ((X.l3 hh).2.2.2.2.2.2.1 d hd.le).2.2 y
    have hF := Z.l13Law.2.2.2.2.2.2.2.1 (raw.M h y d) hM.1
    change primF bulkLaw (raw.M h y d) / d ∈ _
    refine ⟨div_nonneg hF.1 hd.le, ?_⟩
    have hMcap : raw.M h y d ≤ cap * d ^ 3 := hM.2.trans (min_le_left _ _)
    have hFbound : primF bulkLaw (raw.M h y d) ≤ (3 / 2) * (cap * d ^ 3) ^ (1 / 3 : ℝ) :=
      (hF.2.trans (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM.1 hMcap (by norm_num)) (by norm_num))
    rw [Real.mul_rpow hh.cap_pos.le (pow_nonneg hd.le 3),
      show (d ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = d by
        rw [← Real.rpow_natCast_mul hd.le]; norm_num] at hFbound
    rw [div_le_iff₀ hd]
    linarith

private theorem siteTrial_le_coulomb {h : R3 → ℝ} {cap decay : ℝ}
    (hh : PositiveDensity h cap decay) (x y : R3) (hyx : y ≠ x) :
    siteTrial h x y ≤ coulombKernel x y ∧ 0 ≤ siteResidual h x y := by
  have h1 : siteTrial h x y ≤ coulombKernel x y := by
    rw [siteTrial, ite_eq_right hyx, coulombKernel]
    exact (Z.site_interval hh X.l3 (fun _ hu => OneSided.C.primF_bulk_bounds hu) x y).2
  exact ⟨h1, by rw [siteResidual, ite_eq_right hyx]; linarith⟩

private theorem siteTrial_contDiff_and_pole_grad {h : R3 → ℝ} {cap decay : ℝ}
    (hh : PositiveDensity h cap decay) (x : R3) :
    ContDiff ℝ 1 (siteTrial h x) ∧
    HasGradientAt (siteTrial h x) (((1 / 2) * h x ^ (-(2 / 3 : ℝ))) • ∇ h x) x := by
  let μ₁ : Measure R3 := Measure.restrict ν (Metric.ball (0 : R3) 1)
  have : IsFiniteMeasure μ₁ :=
    isFiniteMeasure_restrict.mpr (by rw [Z.raw_ball_one]; exact ENNReal.one_ne_top)
  let A : R3 × ℝ → ℝ := fun p => ∫ z, h (p.1 + p.2 • z) ∂μ₁
  have hA : ContDiff ℝ 4 A := by
    have hm : ∀ᵐ z ∂μ₁, z ∈ Metric.closedBall (0 : R3) 1 :=
      (ae_restrict_mem measurableSet_ball).mono fun _ hz => Metric.ball_subset_closedBall hz
    have hF : ContDiff ℝ 4 (fun q : (R3 × ℝ) × R3 => h (q.1.1 + q.1.2 • q.2)) :=
      hh.smooth.comp ((contDiff_fst.comp contDiff_fst).add
        ((contDiff_snd.comp contDiff_fst).smul contDiff_snd))
    exact OneSided.A.contDiff_compact_integral 4 (isCompact_closedBall (0 : R3) 1) hm continuous_id hF
  have hA_zero (y : R3) : A (y, 0) = h y := by
    change (∫ z in Metric.ball (0 : R3) 1, h (y + (0 : ℝ) • z) ∂ν) = h y
    simp only [zero_smul, add_zero, setIntegral_const, measureReal_def, Z.raw_ball_one,
      ENNReal.toReal_one, one_smul]
  have hA_even (y : R3) (t : ℝ) : A (y, -t) = A (y, t) := by
    change (∫ z in Metric.ball (0 : R3) 1, h (y + (-t) • z) ∂ν) =
      ∫ z in Metric.ball (0 : R3) 1, h (y + t • z) ∂ν
    rw [Units.space, Measure.restrict_smul, integral_smul_measure, integral_smul_measure]
    congr 1
    have hpre : (Neg.neg : R3 → R3) ⁻¹' Metric.ball (0 : R3) 1 = Metric.ball (0 : R3) 1 := by
      ext z; simp [Metric.mem_ball]
    have he := (Measure.measurePreserving_neg (volume : Measure R3)).setIntegral_preimage_emb
      (Homeomorph.neg R3).measurableEmbedding (fun z => h (y + t • z)) (Metric.ball 0 1)
    rw [hpre] at he
    convert he using 2
    ext z; simp [neg_smul, smul_neg]
  have hA_deriv_snd (y : R3) : fderiv ℝ A (y, 0) (0, 1) = 0 := by
    let g : ℝ → ℝ := fun t => A (y, t)
    have hg : HasDerivAt g (fderiv ℝ A (y, 0) (0, 1)) 0 := by
      have h1 := ((hA.differentiable (by norm_num) (y, 0)).hasFDerivAt.comp 0
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) y (0 : ℝ))).hasDerivAt
      exact (h1.congr_of_eventuallyEq (.of_forall fun _ => rfl)).congr_deriv
        (by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply])
    have hgn : HasDerivAt g (-(fderiv ℝ A (y, 0) (0, 1))) 0 := by
      have hg' : HasDerivAt g (fderiv ℝ A (y, 0) (0, 1)) (-(0 : ℝ)) := by
        simpa only [neg_zero] using hg
      have h2 := hg'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      have heq : g ∘ (fun t : ℝ => -t) = g := funext fun t => hA_even y t
      rw [heq] at h2
      simpa only [mul_neg, mul_one] using h2
    have hu := hg.unique hgn
    linarith
  have hA_deriv_fst (y : R3) :
      (fderiv ℝ A (y, 0)).comp (inl ℝ R3 ℝ) = fderiv ℝ h y := by
    have h1 : HasFDerivAt (fun z => A (z, 0)) ((fderiv ℝ A (y, 0)).comp (inl ℝ R3 ℝ)) y := by
      simpa only [Function.comp_def] using
        (hA.differentiable (by norm_num) (y, 0)).hasFDerivAt.comp y
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) y (0 : ℝ))
    have heq : (fun z => A (z, 0)) = h := funext hA_zero
    rw [heq] at h1
    exact h1.unique (hh.smooth.differentiable (by norm_num) y).hasFDerivAt
  have hA_fderiv_zero (y : R3) :
      fderiv ℝ A (y, 0) = (fderiv ℝ h y).comp (fst ℝ R3 ℝ) := by
    apply ContinuousLinearMap.ext
    intro p
    have hp : p = inl ℝ R3 ℝ p.1 + p.2 • ((0 : R3), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hp, map_add, map_smul]
    change (fderiv ℝ A (y, 0)).comp (inl ℝ R3 ℝ) p.1 + p.2 * fderiv ℝ A (y, 0) (0, 1) = _
    rw [hA_deriv_fst y, hA_deriv_snd y, mul_zero, add_zero]
    rfl
  let B : R3 → ℝ := fun y => A (y, ‖y - x‖)
  have hB_deriv_x : HasFDerivAt B (fderiv ℝ h x) x := by
    let φ : R3 → R3 × ℝ := fun y => (y, ‖y - x‖)
    have hφ_cont : Continuous φ := continuous_id.prodMk (continuous_id.sub continuous_const).norm
    have hφx : φ x = (x, 0) := by simp [φ]
    have hAx : HasFDerivAt A ((fderiv ℝ h x).comp (fst ℝ R3 ℝ)) (x, 0) :=
      hA_fderiv_zero x ▸ (hA.differentiable (by norm_num) (x, 0)).hasFDerivAt
    have hLo := hAx.isLittleO.comp_tendsto (hφx ▸ hφ_cont.continuousAt.tendsto)
    have hO : (fun y : R3 => φ y - (x, 0)) =O[𝓝 x] (fun y : R3 => y - x) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
      rw [one_mul]
      change ‖(y - x, ‖y - x‖ - (0 : ℝ))‖ ≤ ‖y - x‖
      rw [sub_zero, Prod.norm_def, Real.norm_of_nonneg (norm_nonneg _), max_self]
    have hLo' := hLo.trans_isBigO hO
    refine hasFDerivAt_iff_isLittleO.mpr ?_
    refine hLo'.congr' (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun _ => rfl)
    change A (y, ‖y - x‖) - A (x, 0) - fderiv ℝ h x (y - x) =
      B y - B x - fderiv ℝ h x (y - x)
    simp [B]
  have hB_deriv_ne {y : R3} (hyx : y ≠ x) :
      HasFDerivAt B
        ((fderiv ℝ A (y, ‖y - x‖)).comp (inl ℝ R3 ℝ) +
          (fderiv ℝ A (y, ‖y - x‖) (0, 1)) • innerSL ℝ (‖y - x‖⁻¹ • (y - x))) y := by
    have hxy : x ≠ y := Ne.symm hyx
    have hd_y : HasFDerivAt (fun z => ‖z - x‖) (innerSL ℝ (‖y - x‖⁻¹ • (y - x))) y := by
      have h1 := S.hasFDerivAt_siteRadius hxy
      have heq : (fun z : R3 => ‖x - z‖) = fun z => ‖z - x‖ := funext fun z => norm_sub_rev x z
      rw [heq, norm_sub_rev x y] at h1
      exact h1
    have hcomp := (hA.differentiable (by norm_num) (y, ‖y - x‖)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).prodMk hd_y)
    refine hcomp.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    have hv : ((v, innerSL ℝ (‖y - x‖⁻¹ • (y - x)) v) : R3 × ℝ) =
        inl ℝ R3 ℝ v + (innerSL ℝ (‖y - x‖⁻¹ • (y - x)) v) • ((0 : R3), (1 : ℝ)) := by
      ext <;> simp
    change fderiv ℝ A (y, ‖y - x‖) (v, innerSL ℝ (‖y - x‖⁻¹ • (y - x)) v) = _
    rw [hv, map_add, map_smul]
    change (fderiv ℝ A (y, ‖y - x‖)).comp (inl ℝ R3 ℝ) v +
      innerSL ℝ (‖y - x‖⁻¹ • (y - x)) v * fderiv ℝ A (y, ‖y - x‖) (0, 1) =
      (fderiv ℝ A (y, ‖y - x‖)).comp (inl ℝ R3 ℝ) v +
      fderiv ℝ A (y, ‖y - x‖) (0, 1) * innerSL ℝ (‖y - x‖⁻¹ • (y - x)) v
    ring
  have hB_contDiff : ContDiff ℝ 1 B := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun y => ?_, ?_⟩
    · by_cases hyx : y = x
      · exact hyx ▸ hB_deriv_x.differentiableAt
      · exact (hB_deriv_ne hyx).differentiableAt
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hyx : y = x
    · subst hyx
      have hφ_cont : Continuous (fun z : R3 => (z, ‖z - y‖)) :=
        continuous_id.prodMk (continuous_id.sub continuous_const).norm
      have hF1 : Continuous (fun z : R3 => (fderiv ℝ A (z, ‖z - y‖)).comp (inl ℝ R3 ℝ)) :=
        ((hA.continuous_fderiv (by norm_num)).comp hφ_cont).clm_comp continuous_const
      have hF2 : Continuous (fun z : R3 => |fderiv ℝ A (z, ‖z - y‖) (0, 1)|) :=
        (((hA.continuous_fderiv (by norm_num)).comp hφ_cont).clm_apply continuous_const).abs
      have hbound (z : R3) :
          ‖fderiv ℝ B z - (fderiv ℝ A (z, ‖z - y‖)).comp (inl ℝ R3 ℝ)‖ ≤
            |fderiv ℝ A (z, ‖z - y‖) (0, 1)| := by
        by_cases hzy : z = y
        · subst hzy
          rw [hB_deriv_x.fderiv, sub_self, norm_zero, hA_deriv_fst z, sub_self, norm_zero]
          exact abs_nonneg _
        · rw [(hB_deriv_ne hzy).fderiv, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          have hd0 : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
          have hu : ‖‖z - y‖⁻¹ • (z - y)‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd0.le), inv_mul_cancel₀ hd0.ne']
          have hL : ‖innerSL ℝ (‖z - y‖⁻¹ • (z - y))‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
            rw [innerSL_apply_apply, one_mul]
            exact (norm_inner_le_norm _ _).trans (by rw [hu, one_mul])
          exact mul_le_of_le_one_right (abs_nonneg _) hL
      have hF1_lim : Tendsto (fun z => (fderiv ℝ A (z, ‖z - y‖)).comp (inl ℝ R3 ℝ))
          (𝓝 y) (𝓝 (fderiv ℝ B y)) := by
        have h := (hF1.continuousAt (x := y)).tendsto
        simpa only [sub_self, norm_zero, hA_deriv_fst y, hB_deriv_x.fderiv] using h
      have hF2_lim : Tendsto (fun z => |fderiv ℝ A (z, ‖z - y‖) (0, 1)|) (𝓝 y) (𝓝 0) := by
        have h := (hF2.continuousAt (x := y)).tendsto
        simpa only [sub_self, norm_zero, hA_deriv_snd y, abs_zero] using h
      have hdiff_lim : Tendsto (fun z => fderiv ℝ B z - (fderiv ℝ A (z, ‖z - y‖)).comp (inl ℝ R3 ℝ))
          (𝓝 y) (𝓝 0) :=
        squeeze_zero_norm hbound hF2_lim
      have hsum := hdiff_lim.add hF1_lim
      have hsum' : Tendsto (fun x => fderiv ℝ B x) (𝓝 y) (𝓝 (fderiv ℝ B y)) := by
        simpa only [sub_add_cancel, zero_add] using hsum
      exact hsum'
    · have hB_cd : ContDiffAt ℝ 1 B y := by
        have hnorm : ContDiffAt ℝ 1 (fun z => ‖z - x‖) y :=
          (contDiff_id.sub contDiff_const).contDiffAt.norm ℝ (sub_ne_zero.mpr hyx)
        exact (hA.of_le (by norm_num)).contDiffAt.comp y (contDiffAt_id.prodMk hnorm)
      exact hB_cd.continuousAt_fderiv (by norm_num)
  let g : R3 → ℝ := fun y => (3 / 2) * B y ^ (1 / 3 : ℝ) - (1 / 2) * ‖y - x‖ ^ 2 * B y
  have hBx : B x = h x := by simpa only [B, sub_self, norm_zero] using hA_zero x
  have hsq_cd : ContDiff ℝ 1 (fun y : R3 => ‖y - x‖ ^ 2) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).of_le le_top
  have hsq_deriv : HasFDerivAt (fun y : R3 => ‖y - x‖ ^ 2) (0 : R3 →L[ℝ] ℝ) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [add_sub_cancel_left, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_apply, sub_zero]
    exact Asymptotics.isLittleO_iff.mpr fun ε hε =>
      Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun y hy => by
        rw [dist_zero_right] at hy
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)⟩
  have hg_cd : ContDiffAt ℝ 1 g x := by
    have hrpow : ContDiffAt ℝ 1 (fun t : ℝ => t ^ (1 / 3 : ℝ)) (B x) :=
      Real.contDiffAt_rpow_const (Or.inl (hBx ▸ (hh.pos x).ne'))
    have hterm1 : ContDiffAt ℝ 1 (fun y => (3 / 2 : ℝ) * B y ^ (1 / 3 : ℝ)) x :=
      contDiffAt_const.mul (hrpow.comp x hB_contDiff.contDiffAt)
    have hterm2 : ContDiffAt ℝ 1 (fun y => (1 / 2 : ℝ) * ‖y - x‖ ^ 2 * B y) x :=
      (contDiffAt_const.mul hsq_cd.contDiffAt).mul hB_contDiff.contDiffAt
    exact hterm1.sub hterm2
  have hg_grad : HasGradientAt g (((1 / 2) * h x ^ (-(2 / 3 : ℝ))) • ∇ h x) x := by
    have hrpow_d : HasDerivAt (fun t : ℝ => t ^ (1 / 3 : ℝ))
        ((1 / 3 : ℝ) * h x ^ (-(2 / 3 : ℝ))) (B x) := by
      rw [hBx]
      have hd := Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl (hh.pos x).ne')
      simpa only [show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num] using hd
    have h1 : HasFDerivAt (fun y => (3 / 2 : ℝ) * B y ^ (1 / 3 : ℝ))
        (((1 / 2) * h x ^ (-(2 / 3 : ℝ))) • fderiv ℝ h x) x := by
      have hc := (hrpow_d.comp_hasFDerivAt x hB_deriv_x).const_mul (3 / 2 : ℝ)
      refine hc.congr_fderiv ?_
      rw [smul_smul]; congr 1; ring
    have h2 : HasFDerivAt (fun y => (1 / 2 : ℝ) * ‖y - x‖ ^ 2 * B y) (0 : R3 →L[ℝ] ℝ) x := by
      have hm := (hsq_deriv.const_mul (1 / 2 : ℝ)).mul hB_deriv_x
      refine hm.congr_fderiv ?_
      simp [sub_self]
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    have hgh : fderiv ℝ h x = (InnerProductSpace.toDual ℝ R3) (∇ h x) :=
      (hasGradientAt_iff_hasFDerivAt.mp
        (hh.smooth.differentiable (by norm_num) x).hasGradientAt).fderiv
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hsub.congr_fderiv ?_
    rw [hgh, map_smul]
  have hTrial_eq_g : siteTrial h x =ᶠ[𝓝 x] g := by
    have hr_pos : 0 < cap ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hh.cap_pos _
    have hball_mem : Metric.ball x (cap ^ (-(1 / 3 : ℝ))) ∈ 𝓝 x := Metric.ball_mem_nhds x hr_pos
    filter_upwards [hball_mem] with y hy
    by_cases hyx : y = x
    · subst hyx
      simp only [siteTrial, ite_true, g, hBx, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, zero_mul, sub_zero]
    · rw [siteTrial, ite_eq_right hyx]
      have hd0 : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      have hdy : ‖y - x‖ < cap ^ (-(1 / 3 : ℝ)) := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hM_eq : raw.M h y ‖x - y‖ = ‖y - x‖ ^ 3 * B y := by
        rw [norm_sub_rev x y]
        unfold Units.M
        rw [OneSided.A.ballMass_unit _ _ hd0]
        dsimp [B, A, μ₁, Units.dxDensity]
        rw [Units.space, Measure.restrict_smul, integral_smul_measure,
          ENNReal.toReal_ofReal (pow_nonneg c_pos.le 3), smul_eq_mul, integral_const_mul]
      have hB_nn : 0 ≤ B y := integral_nonneg fun _ => (hh.pos _).le
      have hM_lt : raw.M h y ‖x - y‖ < 1 := by
        have hMcap := ((X.l3 hh).2.2.2.2.2.2.1 ‖x - y‖ (norm_nonneg _)).2.2 y |>.2.trans (min_le_left _ _)
        rw [norm_sub_rev x y] at hMcap
        have hcube : ‖y - x‖ ^ 3 < cap⁻¹ := by
          have h1 := pow_lt_pow_left₀ hdy hd0.le (by norm_num : 3 ≠ 0)
          rwa [show (cap ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) = cap⁻¹ by
            rw [← Real.rpow_natCast (cap ^ (-(1 / 3 : ℝ))) 3, ← Real.rpow_mul hh.cap_pos.le]
            norm_num
            exact Real.rpow_neg_one cap] at h1
        rw [norm_sub_rev x y]
        calc raw.M h y ‖y - x‖ ≤ cap * ‖y - x‖ ^ 3 := hMcap
          _ < cap * cap⁻¹ := mul_lt_mul_of_pos_left hcube hh.cap_pos
          _ = 1 := mul_inv_cancel₀ hh.cap_pos.ne'
      have hM_Icc : raw.M h y ‖x - y‖ ∈ Icc (0 : ℝ) 1 :=
        ⟨by rw [hM_eq]; positivity, hM_lt.le⟩
      change primF bulkLaw (raw.M h y ‖x - y‖) / ‖x - y‖ = g y
      rw [OneSided.C.primF_bulk_of_Icc hM_Icc, hM_eq, norm_sub_rev x y,
        Real.mul_rpow (pow_nonneg hd0.le 3) hB_nn,
        show (‖y - x‖ ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = ‖y - x‖ by
          rw [← Real.rpow_natCast_mul hd0.le]; norm_num]
      dsimp [g]
      field_simp [hd0.ne']
  refine ⟨?_, hg_grad.congr_of_eventuallyEq hTrial_eq_g⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hyx : y = x
  · subst hyx
    exact hg_cd.congr_of_eventuallyEq hTrial_eq_g
  · have hEq_y : siteTrial h x =ᶠ[𝓝 y] sitePot (raw.dxDensity h) bulkLaw x := by
      filter_upwards [(isOpen_ne (x := x)).mem_nhds hyx] with z hz
      exact ite_eq_right hz
    have hd0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
    have hd_cd : ContDiffAt ℝ 1 (fun z : R3 => ‖x - z‖) y :=
      (contDiff_const.sub contDiff_id).contDiffAt.norm ℝ (sub_ne_zero.mpr (Ne.symm hyx))
    have hM_cd : ContDiffAt ℝ 1 (fun p : R3 × ℝ => raw.M h p.1 p.2) (y, ‖x - y‖) :=
      (((X.l3 hh).2.2.1).of_le (by norm_num)).contDiffAt
        ((isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd).mem_nhds hd0)
    have hM_pos : 0 < raw.M h y ‖x - y‖ := (((X.l4 hh).1 y).2.1.mapsTo hd0).1
    have hF_cd : ContDiffAt ℝ 1 (primF bulkLaw) (raw.M h y ‖x - y‖) :=
      Z.l13Law.2.2.2.2.1.contDiffAt (Ioi_mem_nhds hM_pos)
    have hpot_cd : ContDiffAt ℝ 1 (sitePot (raw.dxDensity h) bulkLaw x) y := by
      unfold sitePot
      exact (hF_cd.comp y (hM_cd.comp y (contDiffAt_id.prodMk hd_cd))).div hd_cd hd0.ne'
    exact hpot_cd.congr_of_eventuallyEq hEq_y

private theorem siteTrial_tail_and_L2 {h : R3 → ℝ} {cap decay : ℝ}
    (hh : PositiveDensity h cap decay) (hCD : ∀ x, ContDiff ℝ 1 (siteTrial h x)) (x : R3) :
    MemLp (∇ (siteTrial h x)) 2 ν ∧ Integrable (fun y => ‖∇ (siteTrial h x) y‖ ^ 2) ν ∧
    ∃ κ : ℝ, IsLeast (h '' Metric.closedBall x 2) κ ∧ 0 < κ ∧
      ∀ y : R3, 2 ≤ ‖y - x‖ →
        κ ≤ raw.M h y ‖y - x‖ ∧
        ‖∇ (siteTrial h x) y‖ ≤
          (1 + decay * (1 + ‖x‖) ^ 8 * κ ^ (-(2 / 3 : ℝ)) / 140) / ‖y - x‖ ^ 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, hBulkGrad, _, hCut13, _⟩ := Z.l13 hh
  obtain ⟨_, _, κ, hκ, hκ0, htail0⟩ := (hCut13 0).2.2.2 x
  let D := 1 + decay * (1 + ‖x‖) ^ 8 * κ ^ (-(2 / 3 : ℝ)) / 140
  have hD : 0 ≤ D := by have := hh.decay_pos; dsimp [D]; positivity
  have htail (y : R3) (hd : 2 ≤ ‖y - x‖) :
      κ ≤ raw.M h y ‖y - x‖ ∧ ‖∇ (siteTrial h x) y‖ ≤ D / ‖y - x‖ ^ 2 := by
    have hd' : 2 ≤ ‖x - y‖ := by rwa [norm_sub_rev]
    have hM := (htail0 y hd').1
    rw [norm_sub_rev] at hM
    refine ⟨hM, ?_⟩
    have hyx : y ≠ x := fun h => by rw [h, sub_self, norm_zero] at hd; linarith
    have hEq_y : siteTrial h x =ᶠ[𝓝 y] sitePot (raw.dxDensity h) bulkLaw x := by
      filter_upwards [(isOpen_ne (x := x)).mem_nhds hyx] with z hz
      exact ite_eq_right hz
    have hgrad_eq : ∇ (siteTrial h x) y = ∇ (sitePot (raw.dxDensity h) bulkLaw x) y := by
      unfold gradient
      rw [hEq_y.fderiv_eq]
    have hlim : Tendsto (fun j => ‖∇ (sitePot (raw.dxDensity h) (S.bulkCutoffLaw j).f x) y‖)
        atTop (𝓝 ‖∇ (siteTrial h x) y‖) := by
      rw [hgrad_eq, (hBulkGrad x y (Ne.symm hyx)).gradient]
      have hconv (j : ℕ) : ∇ (sitePot (raw.dxDensity h) (S.bulkCutoffLaw j).f x) y =
          (primF (S.bulkCutoffLaw j).f (raw.M h y ‖x - y‖) / ‖x - y‖ ^ 2) •
            (‖x - y‖⁻¹ • (x - y)) +
          (3 * ‖x - y‖ * (S.bulkCutoffLaw j).f (raw.M h y ‖x - y‖)) •
            (sphereMoment h y ‖x - y‖ - sphereMean h y ‖x - y‖ • (‖x - y‖⁻¹ • (x - y))) :=
        ((hCut13 j).2.1 x y (Ne.symm hyx)).gradient
      simp_rw [hconv]
      have hfLim := (Z.l13Law.2.2.2.2.2.2.2.2.2 (raw.M h y ‖x - y‖)).2.1
      have hFLim := (Z.l13Law.2.2.2.2.2.2.2.2.2 (raw.M h y ‖x - y‖)).2.2.2
      exact (((hFLim.div_const _).smul_const _).add
        ((hfLim.const_mul _).smul_const _)).norm
    refine le_of_tendsto hlim (Eventually.of_forall fun j => ?_)
    obtain ⟨_, _, κj, hκj, _, htailj⟩ := (hCut13 j).2.2.2 x
    have hκeq : κj = κ := hκj.unique hκ
    rw [hκeq] at htailj
    simpa only [norm_sub_rev x y] using (htailj y hd').2
  have hgCont : Continuous (∇ (siteTrial h x)) := S.gradient_continuous (hCD x)
  have hcx : x ∈ Metric.closedBall x 2 := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 2).image hgCont.norm |>.exists_isGreatest
    ⟨‖∇ (siteTrial h x) x‖, x, hcx, rfl⟩
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM.2 ⟨x, hcx, rfl⟩)
  let B := 9 * (M + D)
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (add_nonneg hMn hD)
  have hglobal (y : R3) : ‖∇ (siteTrial h x) y‖ ≤ B / (1 + ‖y - x‖) ^ 2 := by
    let d := ‖y - x‖
    have hd : 0 ≤ d := norm_nonneg _
    apply (le_div_iff₀ (by positivity : 0 < (1 + d) ^ 2)).mpr
    by_cases ht' : 2 ≤ d
    · have hle : (1 + d) ^ 2 ≤ 9 * d ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ d - 2 by linarith) hd]
      calc ‖∇ (siteTrial h x) y‖ * (1 + d) ^ 2
          ≤ (D / d ^ 2) * (9 * d ^ 2) := mul_le_mul (htail y ht').2 hle (by positivity) (by positivity)
        _ = 9 * D := by
            have hd0 : d ≠ 0 := by linarith
            rw [mul_comm 9 (d ^ 2), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hd0), mul_comm]
        _ ≤ B := by dsimp [B]; linarith
    · have hby : y ∈ Metric.closedBall x 2 := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using (le_of_not_ge ht')
      have hle : (1 + d) ^ 2 ≤ 9 := by
        have h1 := pow_le_pow_left₀ (show 0 ≤ 1 + d by positivity) (show 1 + d ≤ 3 by linarith) 2
        norm_num at h1; exact h1
      calc ‖∇ (siteTrial h x) y‖ * (1 + d) ^ 2
          ≤ M * 9 := mul_le_mul (hM.2 ⟨y, hby, rfl⟩) hle (by positivity) hMn
        _ ≤ B := by dsimp [B]; linarith
  have hi : Integrable (fun y => ‖∇ (siteTrial h x) y‖ ^ 2) ν := by
    have hf : Integrable (fun y : R3 => ((1 + ‖y - x‖) ^ 4)⁻¹) ν := by
      have hv : Integrable (fun y : R3 => ((1 + ‖y - x‖) ^ 4)⁻¹) volume := by
        simpa only [← sub_eq_add_neg] using S.integrable_siteGradient_bound.comp_add_right (-x)
      change Integrable _ (ENNReal.ofReal (c ^ 3) • volume)
      exact hv.smul_measure ENNReal.ofReal_ne_top
    refine (hf.const_mul (B ^ 2)).mono' (hgCont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    convert pow_le_pow_left₀ (norm_nonneg _) (hglobal y) 2 using 1
    rw [div_pow]; ring
  exact ⟨(memLp_two_iff_integrable_sq_norm hgCont.aestronglyMeasurable).mpr hi, hi, κ, hκ, hκ0, htail⟩

private theorem measurable_coord_R3 (k : Fin 3) : Measurable (fun x : R3 => x k) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).measurable

private theorem measurable_R3_of_coords {α : Type*} [MeasurableSpace α] {f : α → R3}
    (hf : ∀ k : Fin 3, Measurable (fun a => f a k)) : Measurable f := by
  have he : f = (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ (fun a k => f a k) := by
    funext a; ext k; rfl
  rw [he]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp (Measurable.of_eval hf)

private theorem measurable_of_continuous_R3_real {f : R3 × ℝ → ℝ} (hf : Continuous f) :
    Measurable f := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hf' : Continuous (fun q : (Fin 3 → ℝ) × ℝ => f (e.symm q.1, q.2)) :=
    hf.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  have heq : f = (fun q : (Fin 3 → ℝ) × ℝ => f (e.symm q.1, q.2)) ∘
      (fun p : R3 × ℝ => (e p.1, p.2)) := by
    funext ⟨y, t⟩; rfl
  rw [heq]
  exact hf'.measurable.comp ((Measurable.of_eval fun k =>
    (measurable_coord_R3 k).comp measurable_fst).prodMk measurable_snd)

private theorem measurable_R3_sub {α : Type*} [MeasurableSpace α] {f g : α → R3}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a => f a - g a) :=
  measurable_R3_of_coords fun k => by
    have h : (fun a => (f a - g a) k) = fun a => f a k - g a k := by
      funext a; simp only [PiLp.sub_apply]
    rw [h]
    exact ((measurable_coord_R3 k).comp hf).sub ((measurable_coord_R3 k).comp hg)

private theorem measurable_R3_smul {α : Type*} [MeasurableSpace α] {s : α → ℝ} {g : α → R3}
    (hs : Measurable s) (hg : Measurable g) : Measurable (fun a => s a • g a) :=
  measurable_R3_of_coords fun k => by
    have h : (fun a => (s a • g a) k) = fun a => s a * g a k := by
      funext a; simp only [PiLp.smul_apply, smul_eq_mul]
    rw [h]
    exact hs.mul ((measurable_coord_R3 k).comp hg)

private theorem measurableSet_diag_R3 : MeasurableSet {p : R3 × R3 | p.2 = p.1} := by
  have heq : {p : R3 × R3 | p.2 = p.1} = ⋂ k : Fin 3, {p : R3 × R3 | p.2 k = p.1 k} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h k => by rw [h], fun h => by ext k; exact h k⟩
  rw [heq]
  exact MeasurableSet.iInter fun k =>
    measurableSet_eq_fun ((measurable_coord_R3 k).comp measurable_snd)
      ((measurable_coord_R3 k).comp measurable_fst)

private theorem siteTrial_grad_eq_ite {h : R3 → ℝ}
    (hPole : ∀ x, HasGradientAt (siteTrial h x) (((1 / 2) * h x ^ (-(2 / 3 : ℝ))) • ∇ h x) x)
    (hBulkGrad : SiteGradient h bulkLaw) :
    (fun p : R3 × R3 => ∇ (siteTrial h p.1) p.2) =
      fun p => if p.2 = p.1 then ((1 / 2) * h p.1 ^ (-(2 / 3 : ℝ))) • ∇ h p.1
      else (primF bulkLaw (raw.M h p.2 ‖p.1 - p.2‖) / ‖p.1 - p.2‖ ^ 2) • (‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) +
        (3 * ‖p.1 - p.2‖ * bulkLaw (raw.M h p.2 ‖p.1 - p.2‖)) •
          (sphereMoment h p.2 ‖p.1 - p.2‖ -
            sphereMean h p.2 ‖p.1 - p.2‖ • (‖p.1 - p.2‖⁻¹ • (p.1 - p.2))) := by
  funext p
  by_cases hp : p.2 = p.1
  · rw [ite_eq_left hp, hp]
    exact (hPole p.1).gradient
  · rw [ite_eq_right hp]
    have hEq_y : siteTrial h p.1 =ᶠ[𝓝 p.2] sitePot (raw.dxDensity h) bulkLaw p.1 := by
      filter_upwards [(isOpen_ne (x := p.1)).mem_nhds hp] with z hz
      exact ite_eq_right hz
    unfold gradient
    rw [hEq_y.fderiv_eq]
    exact (hBulkGrad p.1 p.2 (Ne.symm hp)).gradient

private theorem measurable_offF_comb {A B C : R3 × R3 → ℝ} {u v : R3 × R3 → R3}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun p : R3 × R3 => A p • u p + B p • (v p - C p • u p)) := by
  refine measurable_R3_of_coords fun k => ?_
  have hc : (fun p : R3 × R3 => (A p • u p + B p • (v p - C p • u p)) k) =
      fun p => A p * u p k + B p * (v p k - C p * u p k) := by
    funext p
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hc]
  have huk := (measurable_coord_R3 k).comp hu
  have hvk := (measurable_coord_R3 k).comp hv
  exact (hA.mul huk).add (hB.mul (hvk.sub (hC.mul huk)))

private theorem siteTrial_rawM_measurable {h : R3 → ℝ} {cap decay : ℝ}
    (hh : PositiveDensity h cap decay) :
    Measurable (fun p : R3 × R3 => raw.M h p.2 ‖p.1 - p.2‖) := by
  let μ₁ : Measure R3 := Measure.restrict ν (Metric.ball (0 : R3) 1)
  have : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    change (ENNReal.ofReal (c ^ 3) • (volume : Measure R3)) (Metric.ball (0 : R3) 1) < ⊤
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  let A : R3 × ℝ → ℝ := fun q => ∫ z : R3, h (q.1 + q.2 • z) ∂μ₁
  have hA_cont : Continuous A :=
    continuous_of_dominated
      (fun q => (by have := hh.smooth.continuous; fun_prop :
        Continuous fun z : R3 => h (q.1 + q.2 • z)).aestronglyMeasurable)
      (fun q => ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (hh.pos _).le]; exact hh.bounded _)
      (integrable_const cap)
      (ae_of_all _ fun z => by have := hh.smooth.continuous; fun_prop)
  have hdiff : Measurable (fun p : R3 × R3 => p.1 - p.2) :=
    measurable_R3_sub measurable_fst measurable_snd
  have hdM : Measurable (fun p : R3 × R3 => ‖p.1 - p.2‖) :=
    continuous_norm.measurable.comp hdiff
  have heq : (fun p : R3 × R3 => raw.M h p.2 ‖p.1 - p.2‖) =
      fun p => ‖p.1 - p.2‖ ^ 3 * A (p.2, ‖p.1 - p.2‖) := by
    funext p
    by_cases hr : 0 < ‖p.1 - p.2‖
    · unfold Units.M
      rw [OneSided.A.ballMass_unit _ _ hr]
      dsimp [A, μ₁, Units.dxDensity]
      rw [Units.space, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (pow_nonneg c_pos.le 3), smul_eq_mul, integral_const_mul]
    · have hr0 : ‖p.1 - p.2‖ = 0 := le_antisymm (not_lt.mp hr) (norm_nonneg _)
      rw [hr0, zero_pow (by norm_num : 3 ≠ 0), zero_mul]
      change ∫ y in Metric.ball p.2 0, raw.dxDensity h y = 0
      simp
  rw [heq]
  exact (hdM.pow_const 3).mul ((measurable_of_continuous_R3_real hA_cont).comp (measurable_snd.prodMk hdM))

private theorem measurable_comp_snd_dist_R3 {F : R3 × ℝ → R3} (hFC : Continuous F) :
    Measurable (fun p : R3 × R3 => F (p.2, ‖p.1 - p.2‖)) :=
  (hFC.comp (continuous_snd.prodMk (continuous_norm.comp (continuous_fst.sub continuous_snd)))).measurable

private theorem measurable_comp_snd_dist_real {F : R3 × ℝ → ℝ} (hFC : Continuous F) :
    Measurable (fun p : R3 × R3 => F (p.2, ‖p.1 - p.2‖)) :=
  (hFC.comp (continuous_snd.prodMk (continuous_norm.comp (continuous_fst.sub continuous_snd)))).measurable

private theorem siteTrial_sphereMoment_measurable {h : R3 → ℝ}
    (hsmomC : Continuous (fun q : R3 × ℝ => sphereMoment h q.1 q.2)) :
    Measurable (fun p : R3 × R3 => sphereMoment h p.2 ‖p.1 - p.2‖) :=
  measurable_comp_snd_dist_R3 (F := fun q : R3 × ℝ => sphereMoment h q.1 q.2) hsmomC

private theorem siteTrial_offF_measurable {h : R3 → ℝ} {cap decay : ℝ}
    (hh : PositiveDensity h cap decay)
    (hsmC : Continuous (fun q : R3 × ℝ => sphereMean h q.1 q.2))
    (hsmomC : Continuous (fun q : R3 × ℝ => sphereMoment h q.1 q.2)) :
    Measurable (fun p : R3 × R3 =>
      (primF bulkLaw (raw.M h p.2 ‖p.1 - p.2‖) / ‖p.1 - p.2‖ ^ 2) • (‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) +
        (3 * ‖p.1 - p.2‖ * bulkLaw (raw.M h p.2 ‖p.1 - p.2‖)) •
          (sphereMoment h p.2 ‖p.1 - p.2‖ -
            sphereMean h p.2 ‖p.1 - p.2‖ • (‖p.1 - p.2‖⁻¹ • (p.1 - p.2)))) := by
  have hdiff : Measurable (fun p : R3 × R3 => p.1 - p.2) :=
    measurable_R3_sub measurable_fst measurable_snd
  have hdM : Measurable (fun p : R3 × R3 => ‖p.1 - p.2‖) :=
    continuous_norm.measurable.comp hdiff
  have hM : Measurable (fun p : R3 × R3 => raw.M h p.2 ‖p.1 - p.2‖) :=
    siteTrial_rawM_measurable hh
  have hFcont : Continuous (primF bulkLaw) :=
    intervalIntegral.continuous_primitive (fun _ _ => S.bulkLaw_integrable.intervalIntegrable) 0
  have hA : Measurable (fun p : R3 × R3 => primF bulkLaw (raw.M h p.2 ‖p.1 - p.2‖) / ‖p.1 - p.2‖ ^ 2) :=
    (hFcont.measurable.comp hM).div (hdM.pow_const 2)
  have hB : Measurable (fun p : R3 × R3 => 3 * ‖p.1 - p.2‖ * bulkLaw (raw.M h p.2 ‖p.1 - p.2‖)) :=
    (measurable_const.mul hdM).mul (S.bulkLaw_measurable.comp hM)
  have hC : Measurable (fun p : R3 × R3 => sphereMean h p.2 ‖p.1 - p.2‖) :=
    measurable_comp_snd_dist_real (F := fun q : R3 × ℝ => sphereMean h q.1 q.2) hsmC
  have hu : Measurable (fun p : R3 × R3 => ‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) :=
    measurable_R3_smul hdM.inv hdiff
  have hv : Measurable (fun p : R3 × R3 => sphereMoment h p.2 ‖p.1 - p.2‖) :=
    siteTrial_sphereMoment_measurable hsmomC
  exact measurable_offF_comb hA hB hC hu hv

private theorem siteTrial_grad_measurable {h : R3 → ℝ} {cap decay : ℝ}
    (hh : PositiveDensity h cap decay)
    (hPole : ∀ x, HasGradientAt (siteTrial h x) (((1 / 2) * h x ^ (-(2 / 3 : ℝ))) • ∇ h x) x)
    (hBulkGrad : SiteGradient h bulkLaw)
    (hsmC : Continuous (fun q : R3 × ℝ => sphereMean h q.1 q.2))
    (hsmomC : Continuous (fun q : R3 × ℝ => sphereMoment h q.1 q.2)) :
    Measurable (fun p : R3 × R3 => ∇ (siteTrial h p.1) p.2) := by
  rw [siteTrial_grad_eq_ite hPole hBulkGrad]
  have hgradH : Continuous (∇ h) := S.gradient_continuous (hh.smooth.of_le (by norm_num))
  have hdiagM : Measurable (fun p : R3 × R3 => ((1 / 2) * h p.1 ^ (-(2 / 3 : ℝ))) • ∇ h p.1) :=
    measurable_R3_of_coords fun k => by
      have hc : (fun p : R3 × R3 => (((1 / 2 : ℝ) * h p.1 ^ (-(2 / 3 : ℝ))) • ∇ h p.1) k) =
          fun p => ((1 / 2 : ℝ) * h p.1 ^ (-(2 / 3 : ℝ))) * (∇ h p.1 k) := by
        funext p; simp only [PiLp.smul_apply, smul_eq_mul]
      rw [hc]
      exact (measurable_const.mul ((hh.smooth.continuous.measurable.comp measurable_fst).pow_const (-(2 / 3 : ℝ)))).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp hgradH).measurable.comp measurable_fst)
  exact Measurable.ite measurableSet_diag_R3 hdiagM (siteTrial_offF_measurable hh hsmC hsmomC)

private theorem siteTrial_joint_measurable {h : R3 → ℝ} {cap decay : ℝ}
    (hh : PositiveDensity h cap decay)
    (hPole : ∀ x, HasGradientAt (siteTrial h x) (((1 / 2) * h x ^ (-(2 / 3 : ℝ))) • ∇ h x) x) :
    Measurable (fun p : R3 × R3 => ∇ (siteTrial h p.1) p.2) ∧
    Measurable (fun p : R3 × R3 => siteResidual h p.1 p.2) ∧
    Measurable (fun p : R3 × R3 => siteResidualGradient h p.1 p.2) := by
  have hdiag : MeasurableSet {p : R3 × R3 | p.2 = p.1} := measurableSet_diag_R3
  have hGradMeas : Measurable (fun p : R3 × R3 => ∇ (siteTrial h p.1) p.2) :=
    siteTrial_grad_measurable hh hPole (Z.l13 hh).2.2.2.2.2.2.2.2.1
      (X.l3 hh).1.continuous (X.l3 hh).2.1.continuous
  have hSitePotMeas : Measurable (fun p : R3 × R3 => sitePot (raw.dxDensity h) bulkLaw p.1 p.2) :=
    Z.site_measurable hh.smooth.continuous S.bulkLaw_integrable
  have hSiteTrialMeas : Measurable (fun p : R3 × R3 => siteTrial h p.1 p.2) := by
    unfold siteTrial
    exact Measurable.ite hdiag
      (measurable_const.mul ((hh.smooth.continuous.measurable.comp measurable_fst).pow_const (1 / 3 : ℝ)))
      hSitePotMeas
  have hResMeas : Measurable (fun p : R3 × R3 => siteResidual h p.1 p.2) := by
    unfold siteResidual coulombKernel
    have hdM : Measurable (fun p : R3 × R3 => ‖p.1 - p.2‖) :=
      continuous_norm.measurable.comp (measurable_R3_sub measurable_fst measurable_snd)
    exact Measurable.ite hdiag measurable_const (hdM.inv.sub hSiteTrialMeas)
  have hCoulGradMeas : Measurable (fun p : R3 × R3 => coulombGradient p.1 p.2) := by
    unfold coulombGradient
    have hvec : Measurable (fun p : R3 × R3 => p.2 - p.1) :=
      measurable_R3_sub measurable_snd measurable_fst
    have hsc : Measurable (fun p : R3 × R3 => -(‖p.2 - p.1‖ ^ 3)⁻¹) :=
      (((continuous_norm.measurable.comp hvec).pow_const 3).inv).neg
    exact Measurable.ite hdiag measurable_const (measurable_R3_smul hsc hvec)
  have hResGradMeas : Measurable (fun p : R3 × R3 => siteResidualGradient h p.1 p.2) := by
    unfold siteResidualGradient
    exact Measurable.ite hdiag measurable_const (measurable_R3_sub hCoulGradMeas hGradMeas)
  exact ⟨hGradMeas, hResMeas, hResGradMeas⟩

private theorem pot_h_and_pool {h : R3 → ℝ} {cap decay : ℝ}
    (hh : PositiveDensity h cap decay) (h7 : L7Statement) (h9 : L9Statement) :
    let b₀ := raw.pool h
    let Q := raw.Q h
    let m := raw.mass h
    ContDiff ℝ 1 (raw.pot h) ∧ FieldDecay (raw.pot h) (greenBound m decay 1) (greenBound m decay 2) ∧
    ContDiff ℝ 1 (raw.pot b₀) ∧
    FieldDecay (raw.pot b₀) (2 * greenBound m decay 1) (2 * greenBound m decay 2) ∧
    raw.pot b₀ = raw.pot h - Q ∧
    CoulombFinite raw b₀ ∧
    MemLp (∇ (raw.pot b₀)) 2 ν ∧ Integrable (fun y => ‖∇ (raw.pot b₀) y‖ ^ 2) ν ∧
    raw.energy b₀ = (1 / 6) * ∫ y, ‖∇ (raw.pot b₀) y‖ ^ 2 ∂ν ∧
    (∀ w : R3 → ℝ, ContDiff ℝ 1 w → HasCompactSupport w → WeakPair (raw.pot b₀) b₀ w) := by
  dsimp only
  let m := raw.mass h
  let b₀ := raw.pool h
  let Q := raw.Q h
  let D₀ := greenBound m decay 1
  let D₁ := greenBound m decay 2
  have hm : 0 < m := (X.densityIntegrability hh).2.2.1
  have hhInt : Integrable h ν := (X.densityIntegrability hh).1
  have hhAdm : AdmissibleBg (raw.dxDensity h) :=
    Z.raw_admissible hhInt (fun y => ⟨(hh.pos y).le, hh.bounded y⟩)
  obtain ⟨_, hbAdm, hbCap, _, _, _, hbOne, _, _, _, _, hQ13⟩ := Z.l13 hh
  have hbAbs : (fun y => |b₀ y|) = b₀ := funext fun y => abs_of_nonneg (hbCap y).1
  have hbInt : Integrable b₀ ν := hbAbs ▸ hbOne.1
  obtain ⟨_, _, _, _, hQc, hQdec, _, hQweak, _⟩ := Z.l15_of h7 h9 hh
  have hSm_zero : raw.S h m = 0 := funext fun y => ((X.l4 hh).2.2.2.2.2.1 m le_rfl y).2
  have h6m := (X.l6 hh).2.2 m hm.le
  have hUm_eq : raw.U h m = raw.pot h := by
    have h1 := h6m.2.2.2.1
    rw [hSm_zero, sub_zero] at h1
    exact h1
  have hPotH2 : ContDiff ℝ 2 (raw.pot h) := hUm_eq ▸ h6m.1
  have hPotH1 : ContDiff ℝ 1 (raw.pot h) := hPotH2.of_le (by norm_num)
  have hPotHDec : FieldDecay (raw.pot h) D₀ D₁ := hUm_eq ▸ h6m.2.2.2.2.1
  have hPotHWeak : ∀ w, ContDiff ℝ 1 w → HasCompactSupport w → WeakPair (raw.pot h) h w := by
    have hψ2 : ContDiff ℝ 2 (raw.psi h m) := contDiff_const.mul h6m.1
    have hψ1 : ContDiff ℝ 1 (raw.psi h m) := hψ2.of_le (by norm_num)
    have hψdec : FieldDecay (raw.psi h m) ((2 / 3) * D₀) ((2 / 3) * D₁) := by
      intro y
      constructor
      · change |(2 / 3 : ℝ) * raw.U h m y| ≤ _
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (h6m.2.2.2.2.1 y).1 (by norm_num)
      · rw [Z.psi_gradient h6m.1 y, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
          mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (h6m.2.2.2.2.1 y).2 (by norm_num)
    have hklap : ∀ y, ((2 / 3 : ℝ) * h y) = -S.testLaplacian (raw.psi h m) y / 3 := by
      intro y
      have hl := (h6m.2.2.2.2.2 y).2.1
      have hs0 : raw.S h m y = 0 := congr_fun hSm_zero y
      rw [hs0, sub_zero] at hl
      linarith
    have hkInt : Integrable (fun y => (2 / 3 : ℝ) * h y) ν := hhInt.const_mul (2 / 3)
    have hkBdd : ∃ B : ℝ, ∀ᵐ y ∂ν, |(2 / 3 : ℝ) * h y| ≤ B := by
      refine ⟨(2 / 3) * cap, ae_of_all _ fun y => ?_⟩
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), abs_of_nonneg (hh.pos y).le]
      exact mul_le_mul_of_nonneg_left (hh.bounded y) (by norm_num)
    have hwp := ((X.l5 hψ1 hψdec).1 hψ2 hklap hkInt hkBdd).2.2
    intro w hw hws
    obtain ⟨hkw, hinner, heq⟩ := hwp w hw hws
    have hhw : Integrable (h * w) ν := by
      refine (hkw.const_mul (3 / 2 : ℝ)).congr (ae_of_all _ fun y => ?_)
      change (3 / 2 : ℝ) * ((2 / 3 : ℝ) * h y * w y) = h y * w y
      ring
    have hgrad_eq : ∀ y, ∇ (raw.pot h) y = (3 / 2 : ℝ) • ∇ (raw.psi h m) y := by
      intro y
      rw [← hUm_eq, Z.psi_gradient h6m.1 y, smul_smul]; norm_num
    have hinner' : Integrable (fun y => inner ℝ (∇ (raw.pot h) y) (∇ w y)) ν := by
      refine (hinner.const_mul (3 / 2 : ℝ)).congr (ae_of_all _ fun y => ?_)
      dsimp only
      rw [hgrad_eq y, real_inner_smul_left]
    refine ⟨hhw, hinner', ?_⟩
    have h1 : (∫ y, inner ℝ (∇ (raw.pot h) y) (∇ w y) ∂ν) =
        (3 / 2 : ℝ) * ∫ y, inner ℝ (∇ (raw.psi h m) y) (∇ w y) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [hgrad_eq y, real_inner_smul_left]
    have h2 : (∫ y, ((2 / 3 : ℝ) * h y) * w y ∂ν) = (2 / 3 : ℝ) * ∫ y, h y * w y ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => by ring)
    rw [h1, heq, h2]
    ring
  have hPotB_eq : raw.pot b₀ = raw.pot h - Q := by
    funext y
    have hQy : Q y = raw.pot (h - b₀) y := (hQ13 y).2.2.2.2.2.2
    have hdiff : raw.pot (h - b₀) y = raw.pot h y - raw.pot b₀ y := by
      rw [Z.raw_pot_eq, Z.raw_pot_eq, Z.raw_pot_eq,
        ← integral_sub (Z.raw_pot_integrable hhAdm y) (Z.raw_pot_integrable hbAdm y)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (h x - b₀ x) * ‖y - x‖⁻¹ = h x * ‖y - x‖⁻¹ - b₀ x * ‖y - x‖⁻¹
      ring
    change raw.pot b₀ y = raw.pot h y - Q y
    linarith
  have hPotB1 : ContDiff ℝ 1 (raw.pot b₀) := hPotB_eq ▸ hPotH1.sub hQc
  have hPotB_grad (y : R3) : ∇ (raw.pot b₀) y = ∇ (raw.pot h) y - ∇ Q y := by
    rw [hPotB_eq]
    unfold gradient
    rw [fderiv_sub (hPotH1.differentiable one_ne_zero y) (hQc.differentiable one_ne_zero y),
      map_sub]
  have hPotBDec : FieldDecay (raw.pot b₀) (2 * D₀) (2 * D₁) := by
    intro y
    constructor
    · rw [hPotB_eq]
      change |raw.pot h y - Q y| ≤ _
      calc |raw.pot h y - Q y| ≤ |raw.pot h y| + |Q y| := abs_sub _ _
        _ ≤ D₀ / (1 + ‖y‖) + D₀ / (1 + ‖y‖) := add_le_add (hPotHDec y).1 (hQdec y).1
        _ = 2 * D₀ / (1 + ‖y‖) := by ring
    · rw [hPotB_grad y]
      calc ‖∇ (raw.pot h) y - ∇ Q y‖ ≤ ‖∇ (raw.pot h) y‖ + ‖∇ Q y‖ := norm_sub_le _ _
        _ ≤ D₁ / (1 + ‖y‖) ^ 2 + D₁ / (1 + ‖y‖) ^ 2 := add_le_add (hPotHDec y).2 (hQdec y).2
        _ = 2 * D₁ / (1 + ‖y‖) ^ 2 := by ring
  have hPotBWeak : ∀ w, ContDiff ℝ 1 w → HasCompactSupport w → WeakPair (raw.pot b₀) b₀ w := by
    intro w hw hws
    obtain ⟨hhw, hhI, hhEq⟩ := hPotHWeak w hw hws
    obtain ⟨hqw, hqI, hqEq⟩ := hQweak w hw hws
    have hbw : Integrable (b₀ * w) ν := by
      refine (hhw.sub hqw).congr (ae_of_all _ fun y => ?_)
      change h y * w y - (h y - b₀ y) * w y = b₀ y * w y
      ring
    have hbI : Integrable (fun y => inner ℝ (∇ (raw.pot b₀) y) (∇ w y)) ν := by
      refine (hhI.sub hqI).congr (ae_of_all _ fun y => ?_)
      dsimp only [Pi.sub_apply]
      rw [hPotB_grad y, inner_sub_left]
    refine ⟨hbw, hbI, ?_⟩
    have hL : (∫ y, inner ℝ (∇ (raw.pot b₀) y) (∇ w y) ∂ν) =
        (∫ y, inner ℝ (∇ (raw.pot h) y) (∇ w y) ∂ν) - ∫ y, inner ℝ (∇ Q y) (∇ w y) ∂ν := by
      rw [← integral_sub hhI hqI]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [hPotB_grad y, inner_sub_left]
    have hR : (∫ y, b₀ y * w y ∂ν) = (∫ y, h y * w y ∂ν) - ∫ y, (h - b₀) y * w y ∂ν := by
      have hsub := integral_sub hhw hqw
      simp only [Pi.mul_apply] at hsub
      rw [← hsub]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [Pi.sub_apply]
      ring
    rw [hL, hhEq, hqEq, hR]
    ring
  have h5B := ((X.l5 hPotB1 hPotBDec).2 hbInt hPotBWeak).2
    ⟨cap, ae_of_all _ fun y => by rw [abs_of_nonneg (hbCap y).1]; exact (hbCap y).2⟩ rfl
  exact ⟨hPotH1, hPotHDec, hPotB1, hPotBDec, hPotB_eq, h5B.1, h5B.2.1, h5B.2.2.1, h5B.2.2.2,
    hPotBWeak⟩

private theorem hQ_charge_identity {h : R3 → ℝ} {cap decay : ℝ}
    (hh : PositiveDensity h cap decay) (h9 : L9Statement)
    (hBcharge : Integrable (raw.B h) chargeMeasure)
    (hZsq : Integrable (fun u => ‖raw.Z h u‖ ^ 2) chargeMeasure) :
    (∫ y, h y * raw.Q h y ∂ν) =
      (3 / 2) * (∫ u, bulkLaw u * raw.B h u ∂du) +
      (3 / 8) * (∫ u, ‖raw.Z h u‖ ^ 2 ∂chargeMeasure) := by
  have : IsProbabilityMeasure chargeMeasure := Z.l13Law.2.1
  have : SFinite ν := by unfold Units.space; infer_instance
  let P : ℝ × R3 → ℝ := fun p => h p.2 * ((3 / 2 : ℝ) * raw.psi h p.1 p.2)
  have hPm : Measurable P :=
    (hh.smooth.continuous.measurable.comp measurable_snd).mul
      (measurable_const.mul (X.l6 hh).1)
  have hhInt : Integrable h ν := (X.densityIntegrability hh).1
  have hC13 : 0 ≤ cap ^ (1 / 3 : ℝ) := Real.rpow_nonneg hh.cap_pos.le _
  have hPi : Integrable P (chargeMeasure.prod ν) := by
    have hdom : Integrable (fun p : ℝ × R3 => (1 : ℝ) * (((3 / 2 : ℝ) * cap ^ (1 / 3 : ℝ)) * h p.2))
        (chargeMeasure.prod ν) := (integrable_const (1 : ℝ)).mul_prod (hhInt.const_mul _)
    refine hdom.mono' hPm.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p : ℝ × R3 ∂(chargeMeasure.prod ν), p.1 ∈ Ioo (0 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).mpr
        (Z.charge_ae_interior.mono fun u hu => ae_of_all _ fun _ => hu)
    filter_upwards [hmem] with p hp
    have hψb := ((X.l6 hh).2.2 p.1 hp.1.le).2.2.2.2.2 p.2 |>.2.2.2.2.1
    have hr : p.1 ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hp.1.le hp.2.le (by norm_num)
    have hψle : raw.psi h p.1 p.2 ≤ cap ^ (1 / 3 : ℝ) := hψb.2.trans (mul_le_of_le_one_right hC13 hr)
    change ‖h p.2 * ((3 / 2 : ℝ) * raw.psi h p.1 p.2)‖ ≤
      1 * (((3 / 2 : ℝ) * cap ^ (1 / 3 : ℝ)) * h p.2)
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (hh.pos _).le (mul_nonneg (by norm_num) hψb.1))]
    nlinarith [hh.pos p.2, hψle]
  have hQpsi : ∀ y, (∫ u, (3 / 2 : ℝ) * raw.psi h u y ∂chargeMeasure) = raw.Q h y := by
    intro y
    rw [Z.charge_integral, ((Z.l13 hh).2.2.2.2.2.2.2.2.2.2.2 y).2.2.2.2.2.1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => by simp [smul_eq_mul]; ring)
  have hB1eq : EqOn (raw.B1 h) (raw.B h) (Ici 0) := (h9 hh).1
  calc
    (∫ y, h y * raw.Q h y ∂ν)
        = ∫ y, ∫ u, P (u, y) ∂chargeMeasure ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only [P]
          rw [← hQpsi y, ← integral_const_mul]
    _ = ∫ p, P p ∂(chargeMeasure.prod ν) := (integral_prod_symm _ hPi).symm
    _ = ∫ u, ∫ y, P (u, y) ∂ν ∂chargeMeasure := integral_prod _ hPi
    _ = (3 / 2) * ∫ u, (raw.B h u + (1 / 4 : ℝ) * ‖raw.Z h u‖ ^ 2) ∂chargeMeasure := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [Z.charge_ae_interior] with u hu
          have hP' : (fun y => P (u, y)) = fun y => (3 / 2 : ℝ) * (h y * raw.psi h u y) := by
            funext y; dsimp [P]; ring
          rw [hP', integral_const_mul]
          have hBeq := hB1eq hu.1.le
          unfold Units.B1 Units.fieldFactor at hBeq
          linarith
    _ = (3 / 2) * ((∫ u, raw.B h u ∂chargeMeasure) + (1 / 4) * ∫ u, ‖raw.Z h u‖ ^ 2 ∂chargeMeasure) := by
          rw [integral_add hBcharge (hZsq.const_mul (1 / 4)), integral_const_mul]
    _ = _ := by
          rw [Z.charge_integral]
          simp only [smul_eq_mul]
          ring

/-- Target theorem `trial_of`: Lemma 1 (`T2L1Statement`), conditional only on Cluster Y's
`L7Statement`, `L9Statement`, `L10Statement`. -/
theorem trial_of (h7 : L7Statement) (h9 : L9Statement) (h10 : L10Statement) : T2L1Statement := by
  intro h cap decay ht
  dsimp only
  have : IsProbabilityMeasure chargeMeasure := Z.l13Law.2.1
  let hh := ht.positive
  let b₀ := raw.pool h
  let Q := raw.Q h
  let m := raw.mass h
  let μ := Measure.prod ν ν
  -- Consume R2 addendum so `trialPoolAddendum` is also wired directly into `trial_of`.
  have ⟨hbCap, hbIntR2, _⟩ := trialPoolAddendum ht
  have hbInt : Integrable b₀ ν := hbIntR2.1
  have hhInt : Integrable h ν := ht.mass_integrable
  -- Part 1: C¹ pole extension, bounds, pole gradient, L², tail, and joint measurability.
  have hPart1Core : ∀ x, ContDiff ℝ 1 (siteTrial h x) ∧
      HasGradientAt (siteTrial h x) (((1 / 2) * h x ^ (-(2 / 3 : ℝ))) • ∇ h x) x :=
    fun x => siteTrial_contDiff_and_pole_grad hh x
  have hPart1 : ∀ x : R3, ContDiff ℝ 1 (siteTrial h x) ∧
      (∀ y, siteTrial h x y ∈ Icc 0 ((3 / 2) * cap ^ (1 / 3 : ℝ))) ∧
      (∀ y, y ≠ x → siteTrial h x y ≤ coulombKernel x y ∧ 0 ≤ siteResidual h x y) ∧
      HasGradientAt (siteTrial h x) (((1 / 2) * h x ^ (-(2 / 3 : ℝ))) • ∇ h x) x ∧
      MemLp (∇ (siteTrial h x)) 2 ν ∧ Integrable (fun y => ‖∇ (siteTrial h x) y‖ ^ 2) ν ∧
      ∃ κ : ℝ, IsLeast (h '' Metric.closedBall x 2) κ ∧ 0 < κ ∧
        ∀ y : R3, 2 ≤ ‖y - x‖ →
          κ ≤ raw.M h y ‖y - x‖ ∧
          ‖∇ (siteTrial h x) y‖ ≤
            (1 + decay * (1 + ‖x‖) ^ 8 * κ ^ (-(2 / 3 : ℝ)) / 140) / ‖y - x‖ ^ 2 := by
    intro x
    obtain ⟨hcd, hgrad⟩ := hPart1Core x
    obtain ⟨hmem, hint, κ, hκ, hκ0, htail⟩ := siteTrial_tail_and_L2 hh (fun z => (hPart1Core z).1) x
    exact ⟨hcd, siteTrial_mem_Icc hh x, siteTrial_le_coulomb hh x, hgrad, hmem, hint,
      κ, hκ, hκ0, htail⟩
  obtain ⟨hGradMeas, hResMeas, hResGradMeas⟩ :=
    siteTrial_joint_measurable hh (fun x => (hPart1Core x).2)
  -- Part 2: V_h and V_{b₀} = V_h - Q.
  obtain ⟨hPotH1, hPotHDec, hPotB1, hPotBDec, hPotBEq, hCoulB, hMemB, hIntB, hEnB, hWeakB⟩ :=
    pot_h_and_pool hh h7 h9
  -- Part 3: bulkSelfEnergy and twoSidedCost bound.
  obtain ⟨hDiagNull, _, hSqBulkInt, _, hBulkHInt, hBulkEnEq, _, _⟩ := Z.l14Bulk_of h7 h9 h10 hh
  obtain ⟨_, hBulkBInt, _, hHleB⟩ := Z.l14_of h7 h9 h10 hh
  obtain ⟨_, hBulkTermInt, hZint, hZsqInt, hQc, hQdec, hQrep, hQweak, _, hEnDiff,
      hhQInt, hbQInt⟩ := Z.l15_of h7 h9 hh
  have hAeSq : (fun p : R3 × R3 => h p.1 * ‖∇ (siteTrial h p.1) p.2‖ ^ 2) =ᵐ[μ]
      siteSquare h bulkLaw := by
    have hne : ∀ᵐ p : R3 × R3 ∂μ, p.1 ≠ p.2 := by
      rw [ae_iff]
      simpa only [not_not] using hDiagNull
    filter_upwards [hne] with p hp
    have hEq_y : siteTrial h p.1 =ᶠ[𝓝 p.2] sitePot (raw.dxDensity h) bulkLaw p.1 := by
      filter_upwards [(isOpen_ne (x := p.1)).mem_nhds (Ne.symm hp)] with z hz
      exact ite_eq_right hz
    dsimp only [siteSquare]
    unfold gradient
    rw [hEq_y.fderiv_eq]
  have hSqTrialInt : Integrable (fun p : R3 × R3 => h p.1 * ‖∇ (siteTrial h p.1) p.2‖ ^ 2) μ :=
    hSqBulkInt.congr hAeSq.symm
  have hBulkSelfEq : bulkSelfEnergy h = (3 / 2) * ∫ u, bulkLaw u ^ 2 * raw.H h u ∂du := by
    unfold bulkSelfEnergy
    rw [integral_congr_ae hAeSq]
    exact hBulkEnEq
  -- Main twoSidedCost bound (1.4): combine raw.energy (h - b₀), bulkSelfEnergy h, and ∫ b₀ Q.
  have hQweakQ := ((X.l5 hQc hQdec).2 (hhInt.sub hbInt) hQweak).1 Q
    (greenBound m decay 1) (greenBound m decay 2) hQc hQdec
  have hbQ_eq : (∫ y, b₀ y * Q y ∂ν) = (∫ y, h y * Q y ∂ν) - (1 / 3) * ∫ y, ‖∇ Q y‖ ^ 2 ∂ν := by
    have hw : (∫ y, inner ℝ (∇ Q y) (∇ Q y) ∂ν) = 3 * ∫ y, (h - b₀) y * Q y ∂ν := hQweakQ.2.2
    have hL : (∫ y, inner ℝ (∇ Q y) (∇ Q y) ∂ν) = ∫ y, ‖∇ Q y‖ ^ 2 ∂ν :=
      integral_congr_ae (ae_of_all _ fun y => real_inner_self_eq_norm_sq _)
    have hR : (∫ y, (h - b₀) y * Q y ∂ν) = (∫ y, h y * Q y ∂ν) - ∫ y, b₀ y * Q y ∂ν := by
      have hsub := integral_sub hhQInt hbQInt
      simp only [Pi.mul_apply] at hsub
      rw [← hsub]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [Pi.sub_apply]
      ring
    rw [hL, hR] at hw
    linarith
  have hQnormSq : (∫ y, ‖∇ Q y‖ ^ 2 ∂ν) = (9 / 4) * ‖∫ u, raw.Z h u ∂chargeMeasure‖ ^ 2 := by
    let zMean : raw.Field := (3 / 2 : ℝ) • ∫ u, raw.Z h u ∂chargeMeasure
    have h1 : ‖zMean‖ ^ 2 = ∫ y, ‖∇ Q y‖ ^ 2 ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hQrep.2.mono fun y hy => ?_)
      dsimp only [zMean] at hy ⊢
      rw [hy, real_inner_self_eq_norm_sq]
    rw [← h1]
    dsimp only [zMean]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    ring
  have hfBInt : Integrable (fun u => bulkLaw u * raw.B h u) du := by
    refine (hBulkTermInt.sub hBulkBInt).congr (ae_of_all _ fun u => ?_)
    dsimp only [Pi.sub_apply, bulkTerm]; ring
  have hBcharge : Integrable (raw.B h) chargeMeasure := by
    have hfB_vol : Integrable (fun u => bulkLaw u * raw.B h u) volume := by
      have hfBon : IntegrableOn (fun u => bulkLaw u * raw.B h u) (Ioo (0 : ℝ) 1) volume := hfBInt
      refine (hfBon.integrable_indicator measurableSet_Ioo).congr (ae_of_all _ fun u => ?_)
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · exact indicator_of_mem hu _
      · dsimp only
        rw [indicator_of_notMem hu, show bulkLaw u = 0 from ite_eq_right hu, zero_mul]
    rw [chargeMeasure, integrable_withDensity_iff_integrable_smul'
      S.bulkLaw_measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (S.bulkLaw_nonneg _), smul_eq_mul] using hfB_vol
  have hhQ_eq := hQ_charge_identity hh h9 hBcharge hZsqInt
  have hbulkSplit : (∫ u, bulkTerm h u ∂du) =
      (∫ u, bulkLaw u * raw.B h u ∂du) + ∫ u, bulkLaw u ^ 2 * raw.B h u ∂du := by
    rw [← integral_add hfBInt hBulkBInt]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    unfold bulkTerm; ring
  have hMain : twoSidedCost h ≤ (3 / 2) * (∫ u, bulkTerm h u ∂du) + (3 / 8) * variance (raw.Z h) := by
    unfold twoSidedCost variance
    rw [hEnDiff, hBulkSelfEq, hbulkSplit]
    linarith [hHleB, hbQ_eq, hhQ_eq, hQnormSq]
  exact ⟨hMain, hPart1, hGradMeas, hResMeas, hResGradMeas,
    hPotH1, hPotHDec, hPotB1, hPotBDec, hPotBEq, hCoulB, hMemB, hIntB, hEnB, hWeakB,
    hSqTrialInt, hBulkHInt, hBulkSelfEq, hBulkTermInt, hZint, hZsqInt, hbQInt⟩

end

end LiebOxford.Blueprint.T2.A
