import LO_C0_Y_WaveSlab
import Mathlib.Analysis.Convex.Deriv

/-!
# L11: Curvature Inequality and Concavity of `φ = B^{3/2}`

Proves `L11Statement` from `L3Statement`, `L3bStatement`, `L4Statement`,
`L4SubstitutionStatement`, `L5Statement`, and `L6Statement`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Gradient BigOperators
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Y
noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space

/-- Proof of `L11Statement` from cluster-X hypotheses `L3`–`L6`. -/
theorem l11_of (h3 : L3Statement) (h3b : L3bStatement) (h4 : L4Statement)
    (h4s : L4SubstitutionStatement) (h5 : L5Statement) (h6 : L6Statement) : L11Statement := by
  intro h C A hh
  have h7 := l7_of h3 h4 h5 h6 hh
  have h9 := l9_of h3 h4 h4s h5 h6 hh
  have h10 := l10_of h3 h3b h4 h4s h5 h6 hh
  let m := raw.mass h
  let b := raw.B h
  let φ := raw.phi h
  let z := raw.Z h
  have hb_cont : ContinuousOn b (Ici 0) := h7.2.2.2.2.1
  have hb_zero : b 0 = 0 := h7.2.2.2.2.2.2.1
  have hb_cd2 : ContDiffOn ℝ 2 b (Ioi 0) := h9.2.1
  have hb_pos : ∀ u, 0 < u → 0 < b u := fun u hu => (h9.2.2 u hu).2.2.2.1.1
  have hb_le : ∀ u, 0 < u → b u ≤ raw.power h * u ^ (2 / 3 : ℝ) :=
    fun u hu => (h9.2.2 u hu).2.2.2.1.2
  have hdb_nn : ∀ u, 0 < u → 0 ≤ deriv b u := fun u hu => (h9.2.2 u hu).2.2.2.2.1.1
  have hdb_eq : ∀ u, 0 < u → deriv b u = (2 / 3 : ℝ) * ∫ y, raw.q h u y * raw.S h u y ∂ν := by
    intro u hu
    have hB1_d : HasDerivAt (raw.B1 h) ((2 / 3 : ℝ) * ∫ y, raw.q h u y * raw.S h u y ∂ν) u :=
      (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu).2.2.2.2.2.1
    have hB_d : HasDerivAt b ((2 / 3 : ℝ) * ∫ y, raw.q h u y * raw.S h u y ∂ν) u := by
      refine hB1_d.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu] with t ht
      exact (h9.1 (mem_Ici.mpr (show (0 : ℝ) < t from ht).le)).symm
    exact hB_d.deriv
  -- 1. Interior identity: -2 * d2 b u - ‖Z'(u)‖^2 = (4/9) ∫ q_u^4 σ_u
  have hint_id : ∀ u ∈ Ioo 0 m,
      let g := fun y => raw.q h u y ^ 4 * raw.sigma h u y
      Integrable g ν ∧ -2 * d2 b u - ‖deriv z u‖ ^ 2 = (4 / 9 : ℝ) * ∫ y, g y ∂ν := by
    intro u hu
    set g : R3 → ℝ := fun y => raw.q h u y ^ 4 * raw.sigma h u y
    have hq4_int : Integrable (fun y => raw.q h u y ^ 4) ν :=
      (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu.1).2.2.2.2.1
    have hr_cd : ContDiff ℝ 4 (raw.r h u) := by
      have hcd := (h4 hh).2.1
      have hopen : IsOpen {p : ℝ × R3 | p.1 ∈ Ioo 0 m} := isOpen_Ioo.preimage continuous_fst
      rw [contDiff_iff_contDiffAt]
      intro y
      have hca := hcd.contDiffAt (hopen.mem_nhds (show (u, y) ∈ {p : ℝ × R3 | p.1 ∈ Ioo 0 m} from hu))
      exact hca.comp y ((contDiffAt_const (c := u)).prodMk contDiffAt_id)
    have hgrad_r_cont : Continuous (∇ (raw.r h u)) := by
      have hfd := hr_cd.continuous_fderiv (by norm_num)
      have heq : ∇ (raw.r h u) = fun y =>
          (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ (raw.r h u) y) := by
        funext y; rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ R3).symm.continuous.comp hfd
    have hσ_cont : Continuous (raw.sigma h u) := (continuous_const (y := (1 : ℝ))).sub (hgrad_r_cont.norm.pow 2)
    have hq_cont : Continuous (raw.q h u) := ((h4 hh).2.2.2.1 u hu).continuous
    have hg_int : Integrable g ν := by
      refine hq4_int.mono' ((hq_cont.pow 4).mul hσ_cont).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      have hσ := ((h4 hh).2.2.1 u hu y).2.2.2.2.2.2.2.2.2.2
      have hq4_nn : 0 ≤ raw.q h u y ^ 4 := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg hq4_nn hσ.1.le)]
      exact mul_le_of_le_one_right hq4_nn hσ.2
    -- Pointwise identity ‖∇ q_u y‖^2 = q_u(y)^4 * ‖∇ r_u y‖^2
    have hgrad_q_norm : ∀ y : R3, ‖∇ (raw.q h u) y‖ ^ 2 = raw.q h u y ^ 4 * ‖∇ (raw.r h u) y‖ ^ 2 := by
      intro y
      have h4u := (h4 hh).2.2.1 u hu y
      have hr_pos : 0 < raw.r h u y := h4u.2.2.2.1
      have hq_eq : raw.q h u = fun w => (raw.r h u w)⁻¹ := by
        ext w; unfold Units.q; rw [ite_eq_left hu]
      have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(raw.r h u y ^ 2)⁻¹) (raw.r h u y) :=
        hasDerivAt_inv hr_pos.ne'
      have hfd_r : HasFDerivAt (raw.r h u) (InnerProductSpace.toDual ℝ R3 (∇ (raw.r h u) y)) y :=
        (hr_cd.differentiable (by norm_num) y).hasGradientAt
      have hfd_q : HasGradientAt (raw.q h u)
          ((-(raw.r h u y ^ 2)⁻¹) • ∇ (raw.r h u) y) y := by
        rw [hq_eq]
        have hc := hinv.comp_hasFDerivAt y hfd_r
        refine hc.congr_fderiv ?_
        ext v; simp
      have hgq : ∇ (raw.q h u) y = (-(raw.r h u y ^ 2)⁻¹) • ∇ (raw.r h u) y :=
        hfd_q.gradient
      rw [hgq, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (inv_pos.mpr (pow_pos hr_pos 2)), mul_pow, inv_pow, ← pow_mul]
      have hqy : raw.q h u y = (raw.r h u y)⁻¹ := by unfold Units.q; rw [ite_eq_left hu]
      rw [hqy, inv_pow]
    have h7u := h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu.1
    have hZ_norm : ‖deriv z u‖ ^ 2 = (4 / 9 : ℝ) * ∫ y, raw.q h u y ^ 4 * ‖∇ (raw.r h u) y‖ ^ 2 ∂ν := by
      rw [h7u.2.1.deriv, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
        represents_norm_sq_eq h7u.1]
      norm_num
      congr 1
      exact funext hgrad_q_norm
    have hd2_eq : d2 b u = (-2 / 9 : ℝ) * ∫ y, raw.q h u y ^ 4 ∂ν := h7u.2.2.2.2.2.2.2.1.deriv
    have hgrad_int : Integrable (fun y => raw.q h u y ^ 4 * ‖∇ (raw.r h u) y‖ ^ 2) ν := by
      refine (h7u.1.1.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr (ae_of_all _ fun y => ?_)
      simp [hgrad_q_norm y]
    refine ⟨hg_int, ?_⟩
    rw [hd2_eq, hZ_norm]
    have hsub : (∫ y, raw.q h u y ^ 4 ∂ν) - (∫ y, raw.q h u y ^ 4 * ‖∇ (raw.r h u) y‖ ^ 2 ∂ν) =
        ∫ y, g y ∂ν := by
      rw [← integral_sub hq4_int hgrad_int]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp [g, Units.sigma]; ring
    linarith
  -- 2. Curvature inequality on all u > 0
  have hcurv : ∀ u, 0 < u → ‖deriv z u‖ ^ 2 + (deriv b u) ^ 2 / b u ≤ -2 * d2 b u := by
    intro u hu
    by_cases hum : u < m
    · have huI : u ∈ Ioo 0 m := ⟨hu, hum⟩
      have hid := hint_id u huI
      set g : R3 → ℝ := fun y => raw.q h u y ^ 4 * raw.sigma h u y
      have hH_le_b : raw.H h u ≤ b u := (h10.2.1 u hu.le).2
      have hhK_int : Integrable (raw.hKernel h u) ν := h10.2.2 u huI
      have hH_eq : raw.H h u = ∫ y, raw.hKernel h u y ∂ν := by
        unfold Units.H; rw [ite_eq_left huI, raw_fieldFactor_eq, div_one]
      have hqS_int : Integrable (fun y => raw.q h u y * raw.S h u y) ν :=
        (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu).2.2.1
      set I0 := ∫ y, raw.hKernel h u y ∂ν
      set I1 := ∫ y, raw.q h u y * raw.S h u y ∂ν
      set I2 := ∫ y, g y ∂ν
      have hI0_nn : 0 ≤ I0 := by
        rw [← hH_eq]; exact (h10.2.1 u hu.le).1
      have hI2_nn : 0 ≤ I2 := integral_nonneg fun y =>
        mul_nonneg (by positivity) ((h4 hh).2.2.1 u huI y).2.2.2.2.2.2.2.2.2.2.1.le
      -- Quadratic Cauchy-Schwarz: ∀ t, 0 ≤ t^2 * I0 - 2 * t * I1 + I2
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * I0 - 2 * t * I1 + I2 := by
        intro t
        have hsub_int : Integrable (fun y => t ^ 2 * raw.hKernel h u y - 2 * t * (raw.q h u y * raw.S h u y)) ν :=
          (hhK_int.const_mul (t ^ 2)).sub (hqS_int.const_mul (2 * t))
        have hnn : 0 ≤ ∫ y, (t ^ 2 * raw.hKernel h u y - 2 * t * (raw.q h u y * raw.S h u y) + g y) ∂ν := by
          refine integral_nonneg fun y => ?_
          have h4u := (h4 hh).2.2.1 u huI y
          set r := raw.r h u y
          have hr_pos : 0 < r := h4u.2.2.2.1
          have hq : raw.q h u y = r⁻¹ := by unfold Units.q; rw [ite_eq_left huI]
          have hS : raw.S h u y = sphereMean h y r * raw.sigma h u y := by
            unfold Units.S; rw [ite_eq_right hu.ne', ite_eq_left huI]
          have hσ_nn : 0 ≤ raw.sigma h u y := h4u.2.2.2.2.2.2.2.2.2.2.1.le
          have hsq : 0 ≤ raw.sigma h u y * (t * r * sphereMean h y r - r⁻¹ ^ 2) ^ 2 :=
            mul_nonneg hσ_nn (sq_nonneg _)
          refine hsq.trans_eq ?_
          dsimp [g, Units.hKernel]
          rw [hq, hS]
          field_simp [hr_pos.ne']
          ring
        rw [integral_add hsub_int hid.1, integral_sub (hhK_int.const_mul (t ^ 2)) (hqS_int.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at hnn
        exact hnn
      have hcs : I1 ^ 2 ≤ I0 * I2 := by
        rcases eq_or_lt_of_le hI0_nn with h0 | hpos
        · have hI1_0 : I1 = 0 := by
            by_contra hne
            have hq := hquad ((I2 + 1) / (2 * I1))
            rw [← h0, mul_zero, zero_sub] at hq
            have hsimp : 2 * ((I2 + 1) / (2 * I1)) * I1 = I2 + 1 := by field_simp [hne]
            linarith
          rw [hI1_0, ← h0]; norm_num
        · have hq := hquad (I1 / I0)
          have hsimp : (I1 / I0) ^ 2 * I0 - 2 * (I1 / I0) * I1 = -(I1 ^ 2 / I0) := by
            field_simp [hpos.ne']; ring
          rw [hsimp] at hq
          have hle : I1 ^ 2 / I0 ≤ I2 := by linarith
          exact ((div_le_iff₀ hpos).mp hle).trans_eq (mul_comm _ _)
      have hdb_sq : (deriv b u) ^ 2 / b u ≤ (4 / 9 : ℝ) * I2 := by
        rw [hdb_eq u hu, div_le_iff₀ (hb_pos u hu)]
        have hI0_le : I0 ≤ b u := hH_eq ▸ hH_le_b
        calc
          ((2 / 3 : ℝ) * I1) ^ 2 = (4 / 9 : ℝ) * I1 ^ 2 := by ring
          _ ≤ (4 / 9 : ℝ) * (I0 * I2) := mul_le_mul_of_nonneg_left hcs (by norm_num)
          _ ≤ (4 / 9 : ℝ) * (b u * I2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hI0_le hI2_nn) (by norm_num)
          _ = (4 / 9 : ℝ) * I2 * b u := by ring
      linarith [hid.2]
    · -- u ≥ m: q_u = 0, so Z'(u) = 0, B'(u) = 0, B''(u) = 0
      push Not at hum
      have hq0 : raw.q h u = fun _ => 0 := funext fun y => ((h4 hh).2.2.2.2.2.1 u hum y).1
      have h7u := h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu
      have hgq0 : ∇ (raw.q h u) = fun _ => 0 := by
        refine funext fun y => ?_
        rw [hq0]; unfold gradient
        change (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ (Function.const R3 (0 : ℝ)) y) = 0
        rw [fderiv_const]; simp
      have hZ0 : ‖deriv z u‖ ^ 2 = 0 := by
        rw [h7u.2.1.deriv, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
          represents_norm_sq_eq h7u.1, hgq0]
        simp
      have hdb0 : deriv b u = 0 := by rw [hdb_eq u hu, hq0]; simp
      have hd20 : d2 b u = 0 := by
        unfold d2; dsimp only [b]; rw [h7u.2.2.2.2.2.2.2.1.deriv, hq0]; simp
      rw [hZ0, hdb0, hd20]; norm_num
  -- 3. Derivatives and C² regularity of φ = b^(3/2) on Ioi 0
  have hφ_hd1 : ∀ u, 0 < u → HasDerivAt φ ((3 / 2 : ℝ) * b u ^ (1 / 2 : ℝ) * deriv b u) u := by
    intro u hu
    have hbu := hb_pos u hu
    have hbd : HasDerivAt b (deriv b u) u :=
      ((hb_cd2 u hu).differentiableWithinAt (by norm_num) |>.differentiableAt (Ioi_mem_nhds hu)).hasDerivAt
    have hrp : HasDerivAt (fun x : ℝ => x ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * b u ^ ((3 / 2 : ℝ) - 1)) (b u) :=
      Real.hasDerivAt_rpow_const (Or.inl hbu.ne')
    have hc := hrp.comp u hbd
    refine hc.congr_deriv ?_
    norm_num
  have hφ_d1_eq : ∀ u, 0 < u → deriv φ u = (3 / 2 : ℝ) * b u ^ (1 / 2 : ℝ) * deriv b u :=
    fun u hu => (hφ_hd1 u hu).deriv
  have hφ_hd2 : ∀ u, 0 < u →
      HasDerivAt (deriv φ)
        ((3 / 4 : ℝ) * b u ^ (1 / 2 : ℝ) * (2 * d2 b u + (deriv b u) ^ 2 / b u)) u := by
    intro u hu
    have hbu := hb_pos u hu
    have hbd : HasDerivAt b (deriv b u) u :=
      ((hb_cd2 u hu).differentiableWithinAt (by norm_num) |>.differentiableAt (Ioi_mem_nhds hu)).hasDerivAt
    have hdbd : HasDerivAt (deriv b) (d2 b u) u :=
      (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu).2.2.2.2.2.2.2.1.congr_deriv
        (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu).2.2.2.2.2.2.2.1.deriv.symm
    have hsqrt : HasDerivAt (fun t => b t ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * b u ^ ((1 / 2 : ℝ) - 1) * deriv b u) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hbu.ne')).comp u hbd
    have hprod := (hsqrt.const_mul (3 / 2 : ℝ)).mul hdbd
    have hev : deriv φ =ᶠ[𝓝 u] fun t => (3 / 2 : ℝ) * b t ^ (1 / 2 : ℝ) * deriv b t := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      exact hφ_d1_eq t ht
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    have hpow : b u ^ ((1 / 2 : ℝ) - 1) = b u ^ (1 / 2 : ℝ) / b u := by
      rw [Real.rpow_sub hbu, Real.rpow_one]
    rw [hpow]
    field_simp [hbu.ne']
    ring
  have hφ_d2_eq : ∀ u, 0 < u →
      d2 φ u = (3 / 4 : ℝ) * b u ^ (1 / 2 : ℝ) * (2 * d2 b u + (deriv b u) ^ 2 / b u) :=
    fun u hu => (hφ_hd2 u hu).deriv
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_continuousOn hb_cont
  have hφ_zero : φ 0 = 0 := by
    dsimp [φ, Units.phi]; change b 0 ^ (3 / 2 : ℝ) = 0; rw [hb_zero]; norm_num
  have hφ_cd2 : ContDiffOn ℝ 2 φ (Ioi 0) := by
    have hdb_cont : ContinuousOn (deriv b) (Ioi 0) :=
      hb_cd2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hd2b_cont : ContinuousOn (d2 b) (Ioi 0) := by
      have hcd1 : ContDiffOn ℝ 1 (deriv b) (Ioi 0) :=
        hb_cd2.deriv_of_isOpen isOpen_Ioi (by norm_num)
      exact hcd1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    have hb_cont_pos : ContinuousOn b (Ioi 0) := hb_cont.mono Ioi_subset_Ici_self
    have hsqrt_cont : ContinuousOn (fun u => b u ^ (1 / 2 : ℝ)) (Ioi 0) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp_continuousOn hb_cont_pos
    have hd2φ_cont : ContinuousOn (d2 φ) (Ioi 0) := by
      have hc : ContinuousOn (fun u =>
          (3 / 4 : ℝ) * b u ^ (1 / 2 : ℝ) * (2 * d2 b u + (deriv b u) ^ 2 / b u)) (Ioi 0) :=
        (continuousOn_const.mul hsqrt_cont).mul
          ((continuousOn_const.mul hd2b_cont).add
            ((hdb_cont.pow 2).div hb_cont_pos fun u hu => (hb_pos u hu).ne'))
      exact hc.congr fun u hu => hφ_d2_eq u hu
    have hcd1_dφ : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) :=
      contDiffOn_succ_of_hasDerivAt_open isOpen_Ioi
        (fun u hu => (hφ_hd2 u hu).congr_deriv (hφ_d2_eq u hu).symm)
        (contDiffOn_zero.mpr hd2φ_cont)
    exact contDiffOn_succ_of_hasDerivAt_open isOpen_Ioi
      (fun u hu => (hφ_hd1 u hu).congr_deriv (hφ_d1_eq u hu).symm) hcd1_dφ
  have hφ_mono : MonotoneOn φ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ_cont ?_ ?_
    · rw [interior_Ici]; exact hφ_cd2.differentiableOn (by norm_num)
    · rw [interior_Ici]
      intro u hu
      rw [hφ_d1_eq u hu]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (hb_pos u hu).le _)) (hdb_nn u hu)
  have hφ_conc : ConcaveOn ℝ (Ici 0) φ := by
    refine concaveOn_of_deriv2_nonpos (convex_Ici 0) hφ_cont ?_ ?_ ?_
    · rw [interior_Ici]; exact hφ_cd2.differentiableOn (by norm_num)
    · rw [interior_Ici]
      have hcd1 : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) := hφ_cd2.deriv_of_isOpen isOpen_Ioi (by norm_num)
      exact hcd1.differentiableOn one_ne_zero
    · rw [interior_Ici]
      intro u hu
      change d2 φ u ≤ 0
      rw [hφ_d2_eq u hu]
      have hc := hcurv u hu
      have hneg : 2 * d2 b u + (deriv b u) ^ 2 / b u ≤ 0 := by linarith [sq_nonneg ‖deriv z u‖]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (hb_pos u hu).le _)) hneg
  -- 4. Pointwise inequalities on u > 0
  have hpos_all : ∀ u, 0 < u → 0 < b u ∧ 0 < φ u ∧ φ u ≤ raw.power h ^ (3 / 2 : ℝ) * u ∧
      ‖deriv z u‖ ^ 2 + (deriv b u) ^ 2 / b u ≤ -2 * d2 b u ∧
      ‖deriv z u‖ ^ 2 ≤ (4 / 3 : ℝ) * (-d2 φ u) / φ u ^ (1 / 3 : ℝ) := by
    intro u hu
    have hbu := hb_pos u hu
    have hφu : 0 < φ u := Real.rpow_pos_of_pos hbu _
    have hφ_le : φ u ≤ raw.power h ^ (3 / 2 : ℝ) * u := by
      dsimp [φ, Units.phi]
      have hI_pos := positiveDensity_power_pos hh
      calc
        b u ^ (3 / 2 : ℝ) ≤ (raw.power h * u ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hbu.le (hb_le u hu) (by norm_num)
        _ = raw.power h ^ (3 / 2 : ℝ) * (u ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow hI_pos.le (Real.rpow_nonneg hu.le _)
        _ = raw.power h ^ (3 / 2 : ℝ) * u := by
          rw [← Real.rpow_mul hu.le]; norm_num
    have hcurv_u := hcurv u hu
    have hZ_le : ‖deriv z u‖ ^ 2 ≤ (4 / 3 : ℝ) * (-d2 φ u) / φ u ^ (1 / 3 : ℝ) := by
      have hφ13 : φ u ^ (1 / 3 : ℝ) = b u ^ (1 / 2 : ℝ) := by
        dsimp [φ, Units.phi]
        rw [← Real.rpow_mul hbu.le]; norm_num
      have hb12_pos : 0 < b u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hbu _
      rw [hφ13, hφ_d2_eq u hu]
      have heq : (4 / 3 : ℝ) * (-((3 / 4 : ℝ) * b u ^ (1 / 2 : ℝ) *
          (2 * d2 b u + (deriv b u) ^ 2 / b u))) / b u ^ (1 / 2 : ℝ) =
          -2 * d2 b u - (deriv b u) ^ 2 / b u := by
        field_simp [hb12_pos.ne']
        ring
      rw [heq]
      linarith
    exact ⟨hbu, hφu, hφ_le, hcurv_u, hZ_le⟩
  exact ⟨hφ_cont, hφ_cd2, hφ_mono, hφ_conc, hφ_zero, hpos_all, hint_id⟩

end
end LiebOxford.Blueprint.C0.Y
