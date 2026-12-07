import LO_C0_Y_L11
import LO_C0_Y_L11a

/-!
# L11b & L11c: Consecutive Moment Inequalities and Curvature-Weight Monotonicity

Proves `L11bStatement` and `L11cStatement` from cluster-X hypotheses `L3`–`L6`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Gradient BigOperators
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.Y
noncomputable section

open _root_.LiebOxford.Blueprint.C0.Units (raw)
local notation "ν" => Units.raw.space

/-- Proof of `L11bStatement` from cluster-X hypotheses `L3`–`L6`. -/
theorem l11b_of (h3 : L3Statement) (h3b : L3bStatement) (h4 : L4Statement)
    (h4s : L4SubstitutionStatement) (h5 : L5Statement) (h6 : L6Statement) : L11bStatement := by
  intro h C A hh u hu
  have h7 := l7_of h3 h4 h5 h6 hh
  have h9 := l9_of h3 h4 h4s h5 h6 hh
  have h10 := l10_of h3 h3b h4 h4s h5 h6 hh
  have h11 := l11_of h3 h3b h4 h4s h5 h6 hh
  have h11a := l11a_of h3 h3b h4 h4s h5 h6 hh
  let b := raw.B h
  let X : R3 → ℝ := fun y => raw.q h u y ^ 3 / sphereMean h y (raw.r h u y)
  have hb_sp_pos : ∀ y, 0 < sphereMean h y (raw.r h u y) := (h11a.2.1 u hu).1
  have hq_eq : ∀ y, raw.q h u y = (raw.r h u y)⁻¹ := fun y => by unfold Units.q; rw [ite_eq_left hu]
  have hS_eq : ∀ y, raw.S h u y = sphereMean h y (raw.r h u y) * raw.sigma h u y := fun y => by
    unfold Units.S; rw [ite_eq_right hu.1.ne', ite_eq_left hu]
  -- Pointwise identifications of X^j * hKernel for j = 0, 1, 2, 3
  have hX0 : (fun y => X y ^ 0 * raw.hKernel h u y) = raw.hKernel h u := by
    ext y; simp
  have hX1 : (fun y => X y ^ 1 * raw.hKernel h u y) = fun y => raw.q h u y * raw.S h u y := by
    ext y
    have hr := ((h4 hh).2.2.1 u hu y).2.2.2.1
    have hb := hb_sp_pos y
    dsimp [X, Units.hKernel]
    rw [pow_one, hq_eq y, hS_eq y]
    field_simp [hr.ne', hb.ne']
  have hX2 : (fun y => X y ^ 2 * raw.hKernel h u y) = fun y => raw.q h u y ^ 4 * raw.sigma h u y := by
    ext y
    have hr := ((h4 hh).2.2.1 u hu y).2.2.2.1
    have hb := hb_sp_pos y
    dsimp [X, Units.hKernel]
    rw [hq_eq y]
    field_simp [hr.ne', hb.ne']
  have hX3 : (fun y => X y ^ 3 * raw.hKernel h u y) = fun y => thirdKernel h u y * raw.sigma h u y := by
    ext y
    have hr := ((h4 hh).2.2.1 u hu y).2.2.2.1
    have hb := hb_sp_pos y
    dsimp [X, Units.hKernel, thirdKernel]
    rw [hq_eq y]
    field_simp [hr.ne', hb.ne']
  have hint0 : Integrable (raw.hKernel h u) ν := h10.2.2 u hu
  have hint1 : Integrable (fun y => raw.q h u y * raw.S h u y) ν :=
    (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu.1).2.2.1
  have hint2 : Integrable (fun y => raw.q h u y ^ 4 * raw.sigma h u y) ν := (h11.2.2.2.2.2.2 u hu).1
  have hint3 : Integrable (fun y => thirdKernel h u y * raw.sigma h u y) ν := by
    have htk_int : Integrable (thirdKernel h u) ν := (h11a.2.1 u hu).2.1
    have hr_cd : ContDiff ℝ 4 (raw.r h u) := by
      have hcd := (h4 hh).2.1
      have hopen : IsOpen {p : ℝ × R3 | p.1 ∈ Ioo 0 (raw.mass h)} := isOpen_Ioo.preimage continuous_fst
      rw [contDiff_iff_contDiffAt]
      intro y
      exact (hcd.contDiffAt
        (hopen.mem_nhds (show (u, y) ∈ {p : ℝ × R3 | p.1 ∈ Ioo 0 (raw.mass h)} from hu))).comp y
        ((contDiffAt_const (c := u)).prodMk contDiffAt_id)
    have hgrad_cont : Continuous (∇ (raw.r h u)) := by
      have heq : ∇ (raw.r h u) = fun y =>
          (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ (raw.r h u) y) := by funext y; rfl
      rw [heq]; exact (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (hr_cd.continuous_fderiv (by norm_num))
    have hσ_cont : Continuous (raw.sigma h u) := (continuous_const (y := (1 : ℝ))).sub (hgrad_cont.norm.pow 2)
    refine htk_int.mono' (htk_int.aestronglyMeasurable.mul hσ_cont.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    have hσ := ((h4 hh).2.2.1 u hu y).2.2.2.2.2.2.2.2.2.2
    have htk_nn : 0 ≤ thirdKernel h u y := by
      unfold thirdKernel
      have hr := ((h4 hh).2.2.1 u hu y).2.2.2.1
      rw [hq_eq y]; exact div_nonneg (by positivity) (hb_sp_pos y).le
    rw [Real.norm_of_nonneg (mul_nonneg htk_nn hσ.1.le)]
    exact mul_le_of_le_one_right htk_nn hσ.2
  have hmom_int : ∀ j : ℕ, j ≤ 3 → Integrable (fun y => X y ^ j * raw.hKernel h u y) ν := by
    intro j hj
    interval_cases j
    · rw [hX0]; exact hint0
    · rw [hX1]; exact hint1
    · rw [hX2]; exact hint2
    · rw [hX3]; exact hint3
  -- Strict positivity of deriv b u
  have hdb_eq : deriv b u = (2 / 3 : ℝ) * ∫ y, raw.q h u y * raw.S h u y ∂ν := by
    have hB1_d := (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu.1).2.2.2.2.2.1
    have hB_d : HasDerivAt b ((2 / 3 : ℝ) * ∫ y, raw.q h u y * raw.S h u y ∂ν) u := by
      refine hB1_d.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu.1] with t ht
      exact (h9.1 (mem_Ici.mpr (show (0 : ℝ) < t from ht).le)).symm
    exact hB_d.deriv
  have hdb_pos : 0 < deriv b u := by
    rw [hdb_eq]
    refine mul_pos (by norm_num) ?_
    have hnn : ∀ y, 0 ≤ raw.q h u y * raw.S h u y := fun y => by
      have hr := ((h4 hh).2.2.1 u hu y).2.2.2.1
      have hσ := ((h4 hh).2.2.1 u hu y).2.2.2.2.2.2.2.2.2.2.1
      rw [hq_eq y, hS_eq y]; exact mul_nonneg (by positivity) (mul_nonneg (hb_sp_pos y).le hσ.le)
    rw [integral_pos_iff_support_of_nonneg hnn hint1]
    have hsupp : Function.support (fun y => raw.q h u y * raw.S h u y) = univ := by
      ext y
      simp only [Function.mem_support, mem_univ, iff_true]
      have hr := ((h4 hh).2.2.1 u hu y).2.2.2.1
      have hσ := ((h4 hh).2.2.1 u hu y).2.2.2.2.2.2.2.2.2.2.1
      rw [hq_eq y, hS_eq y]
      exact (mul_pos (inv_pos.mpr hr) (mul_pos (hb_sp_pos y) hσ)).ne'
    rw [hsupp, raw_space_eq, smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos ofReal_c_cubed_ne_zero
      (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : R3) zero_lt_one)
        (measure_mono (subset_univ _))).ne'
  -- Moments M₁, M₂, M₃ and Cauchy-Schwarz M₂^2 ≤ M₁ * M₃
  set M₁ : ℝ := ∫ y, X y ^ 1 * raw.hKernel h u y ∂ν
  set M₂ : ℝ := ∫ y, X y ^ 2 * raw.hKernel h u y ∂ν
  set M₃ : ℝ := ∫ y, X y ^ 3 * raw.hKernel h u y ∂ν
  have hM₁_eq : M₁ = (3 / 2 : ℝ) * deriv b u := by
    dsimp [M₁]; rw [hX1, hdb_eq]; ring
  have hM₁_pos : 0 < M₁ := by rw [hM₁_eq]; positivity
  have hM₂_eq : M₂ = (9 / 4 : ℝ) * (-2 * d2 b u - ‖deriv (raw.Z h) u‖ ^ 2) := by
    dsimp [M₂]; rw [hX2]; linarith [(h11.2.2.2.2.2.2 u hu).2]
  have hM₃_le : M₃ ≤ (27 / 8 : ℝ) * d3 b u := by
    have hd3_eq : d3 b u = (8 / 27 : ℝ) * ∫ y, thirdKernel h u y ∂ν := (h11a.2.1 u hu).2.2.1.deriv
    have hle : M₃ ≤ ∫ y, thirdKernel h u y ∂ν := by
      dsimp [M₃]; rw [hX3]
      refine integral_mono hint3 (h11a.2.1 u hu).2.1 fun y => ?_
      have hσ := ((h4 hh).2.2.1 u hu y).2.2.2.2.2.2.2.2.2.2
      have htk_nn : 0 ≤ thirdKernel h u y := by
        have hr := ((h4 hh).2.2.1 u hu y).2.2.2.1
        unfold thirdKernel; rw [hq_eq y]; exact div_nonneg (by positivity) (hb_sp_pos y).le
      exact mul_le_of_le_one_right htk_nn hσ.2
    rw [hd3_eq]; linarith
  have hcs_mom : M₂ ^ 2 ≤ M₁ * M₃ := by
    set t : ℝ := M₂ / M₁
    have hsub_int : Integrable (fun y =>
        t ^ 2 * (X y ^ 1 * raw.hKernel h u y) - 2 * t * (X y ^ 2 * raw.hKernel h u y)) ν :=
      ((hmom_int 1 (by norm_num)).const_mul (t ^ 2)).sub
        ((hmom_int 2 (by norm_num)).const_mul (2 * t))
    have hquad : 0 ≤ ∫ y, (t ^ 2 * (X y ^ 1 * raw.hKernel h u y) -
        2 * t * (X y ^ 2 * raw.hKernel h u y) + X y ^ 3 * raw.hKernel h u y) ∂ν := by
      refine integral_nonneg fun y => ?_
      have hr := ((h4 hh).2.2.1 u hu y).2.2.2.1
      have hσ_nn := ((h4 hh).2.2.1 u hu y).2.2.2.2.2.2.2.2.2.2.1.le
      have hX_nn : 0 ≤ X y := by
        dsimp [X]; rw [hq_eq y]; exact div_nonneg (by positivity) (hb_sp_pos y).le
      have hhK_nn : 0 ≤ raw.hKernel h u y := by
        unfold Units.hKernel; exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hσ_nn
      have hnn : 0 ≤ X y * (t - X y) ^ 2 * raw.hKernel h u y :=
        mul_nonneg (mul_nonneg hX_nn (sq_nonneg _)) hhK_nn
      refine hnn.trans_eq ?_; ring
    rw [integral_add hsub_int (hmom_int 3 le_rfl),
      integral_sub ((hmom_int 1 (by norm_num)).const_mul (t ^ 2))
        ((hmom_int 2 (by norm_num)).const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hquad
    have hsimp : t ^ 2 * M₁ - 2 * t * M₂ = -(M₂ ^ 2 / M₁) := by
      dsimp [t]; field_simp [hM₁_pos.ne']; ring
    have h1 : 0 ≤ -(M₂ ^ 2 / M₁) + M₃ := by
      have : t ^ 2 * M₁ - 2 * t * M₂ + M₃ = -(M₂ ^ 2 / M₁) + M₃ := by rw [hsimp]
      linarith [hquad]
    have hle : M₂ ^ 2 / M₁ ≤ M₃ := by linarith
    exact ((div_le_iff₀ hM₁_pos).mp hle).trans_eq (mul_comm _ _)
  -- Inequality 1: (-2 B'' - ‖Z'‖^2)^2 ≤ B' B'''
  have hineq1 : (-2 * d2 b u - ‖deriv (raw.Z h) u‖ ^ 2) ^ 2 ≤ deriv b u * d3 b u := by
    have h1 : ((9 / 4 : ℝ) * (-2 * d2 b u - ‖deriv (raw.Z h) u‖ ^ 2)) ^ 2 ≤
        ((3 / 2 : ℝ) * deriv b u) * ((27 / 8 : ℝ) * d3 b u) := by
      calc
        _ = M₂ ^ 2 := by rw [hM₂_eq]
        _ ≤ M₁ * M₃ := hcs_mom
        _ ≤ M₁ * ((27 / 8 : ℝ) * d3 b u) := mul_le_mul_of_nonneg_left hM₃_le hM₁_pos.le
        _ = ((3 / 2 : ℝ) * deriv b u) * ((27 / 8 : ℝ) * d3 b u) := by rw [hM₁_eq]
    nlinarith
  -- Inequality 2: (B')^3 ≤ B^2 B'''
  have hineq2 : deriv b u ^ 3 ≤ b u ^ 2 * d3 b u := by
    have h11u := h11.2.2.2.2.2.1 u hu.1
    have hb_pos : 0 < b u := h11u.1
    have hcurv : deriv b u ^ 2 / b u ≤ -2 * d2 b u - ‖deriv (raw.Z h) u‖ ^ 2 := by
      linarith [h11u.2.2.2.1]
    have hsq : (deriv b u ^ 2 / b u) ^ 2 ≤ (-2 * d2 b u - ‖deriv (raw.Z h) u‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcurv 2
    have hcomb : deriv b u ^ 4 / b u ^ 2 ≤ deriv b u * d3 b u := by
      have hrew : (deriv b u ^ 2 / b u) ^ 2 = deriv b u ^ 4 / b u ^ 2 := by ring
      rw [← hrew]; exact hsq.trans hineq1
    have hmul : deriv b u ^ 4 ≤ deriv b u * d3 b u * b u ^ 2 :=
      (div_le_iff₀ (pow_pos hb_pos 2)).mp hcomb
    have hfac : deriv b u * deriv b u ^ 3 ≤ deriv b u * (b u ^ 2 * d3 b u) := by linarith
    exact le_of_mul_le_mul_left hfac hdb_pos
  exact ⟨hb_sp_pos, hmom_int, hdb_pos, hineq1, hineq2⟩

/-- Proof of `L11cStatement` from cluster-X hypotheses `L3`–`L6`. -/
theorem l11c_of (h3 : L3Statement) (h3b : L3bStatement) (h4 : L4Statement)
    (h4s : L4SubstitutionStatement) (h5 : L5Statement) (h6 : L6Statement) : L11cStatement := by
  intro h C A hh
  have h7 := l7_of h3 h4 h5 h6 hh
  have h9 := l9_of h3 h4 h4s h5 h6 hh
  have h11 := l11_of h3 h3b h4 h4s h5 h6 hh
  have h11a := l11a_of h3 h3b h4 h4s h5 h6 hh
  have h11b := l11b_of h3 h3b h4 h4s h5 h6 hh
  let m := raw.mass h
  let b := raw.B h
  let φ := raw.phi h
  let ratio : ℝ → ℝ := fun u => raw.v h u / u ^ (2 / 3 : ℝ)
  have hb_cd2 : ContDiffOn ℝ 2 b (Ioi 0) := h9.2.1
  have hb_pos : ∀ u, 0 < u → 0 < b u := fun u hu => (h11.2.2.2.2.2.1 u hu).1
  -- 1. Continuity and nonnegativity of vStar on Ioi 0
  have hvStar_cont : ContinuousOn (raw.vStar h) (Ioi 0) := by
    have hb_cont : ContinuousOn b (Ioi 0) := hb_cd2.continuousOn
    have hdb_cont : ContinuousOn (deriv b) (Ioi 0) :=
      hb_cd2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hd2b_cont : ContinuousOn (d2 b) (Ioi 0) := by
      have hcd1 : ContDiffOn ℝ 1 (deriv b) (Ioi 0) := hb_cd2.deriv_of_isOpen isOpen_Ioi (by norm_num)
      exact hcd1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    unfold Units.vStar
    exact (continuousOn_const.mul hd2b_cont).sub
      ((hdb_cont.pow 2).div hb_cont fun u hu => (hb_pos u hu).ne')
  have hvStar_nn : ∀ u, 0 < u → 0 < b u ∧ 0 ≤ raw.vStar h u := by
    intro u hu
    have h11u := h11.2.2.2.2.2.1 u hu
    refine ⟨h11u.1, ?_⟩
    unfold Units.vStar
    linarith [h11u.2.2.2.1, sq_nonneg ‖deriv (raw.Z h) u‖]
  -- 2. Vanishing of vStar on [m, ∞)
  have hvStar_zero : ∀ u, m ≤ u → raw.vStar h u = 0 := by
    intro u hmu
    have hu_pos : 0 < u := lt_of_lt_of_le (positiveDensity_mass_pos hh) hmu
    have hq0 : raw.q h u = fun _ => 0 := funext fun y => ((h4 hh).2.2.2.2.2.1 u hmu y).1
    have hB1_d := (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu_pos).2.2.2.2.2.1
    have hB_d : HasDerivAt b ((2 / 3 : ℝ) * ∫ y, raw.q h u y * raw.S h u y ∂ν) u := by
      refine hB1_d.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu_pos] with t ht
      exact (h9.1 (mem_Ici.mpr (show (0 : ℝ) < t from ht).le)).symm
    have hdb0 : deriv b u = 0 := by rw [hB_d.deriv, hq0]; simp
    have hd20 : d2 b u = 0 := by
      unfold d2; dsimp only [b]
      rw [(h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu_pos).2.2.2.2.2.2.2.1.deriv, hq0]; simp
    unfold Units.vStar
    rw [hdb0, hd20]; norm_num
  -- 3. Curvature majorization and nonnegativity on Ioc 0 1
  have hmaj_Ioc : ∀ u ∈ Ioc (0 : ℝ) 1, ‖deriv (raw.Z h) u‖ ^ 2 ≤ raw.v h u ∧ 0 ≤ ratio u := by
    intro u hu
    have hv_eq : raw.v h u = raw.vStar h u := by unfold Units.v; rw [ite_eq_left hu]
    have h11u := h11.2.2.2.2.2.1 u hu.1
    refine ⟨?_, ?_⟩
    · rw [hv_eq]; unfold Units.vStar; linarith [h11u.2.2.2.1]
    · dsimp [ratio]; rw [hv_eq]
      exact div_nonneg (hvStar_nn u hu.1).2 (Real.rpow_nonneg hu.1.le _)
  -- 4. Continuity of ratio on Ioc 0 1
  have hratio_cont : ContinuousOn ratio (Ioc 0 1) := by
    have hc : ContinuousOn (fun u => raw.vStar h u / u ^ (2 / 3 : ℝ)) (Ioc 0 1) :=
      (hvStar_cont.mono fun u (hu : u ∈ Ioc (0 : ℝ) 1) => hu.1).div
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousOn)
        fun u hu => (Real.rpow_pos_of_pos hu.1 _).ne'
    refine hc.congr fun u hu => ?_
    dsimp [ratio]; unfold Units.v; rw [ite_eq_left hu]
  -- 5. C³ regularity of φ and identity φ φ''' - φ' φ'' = (3/2)(b^2 b''' - b'^3) on Ioo 0 m
  have hφ_d1_eq : ∀ u, 0 < u → deriv φ u = (3 / 2 : ℝ) * b u ^ (1 / 2 : ℝ) * deriv b u := by
    intro u hu
    have hbu := hb_pos u hu
    have hbd : HasDerivAt b (deriv b u) u :=
      ((hb_cd2 u hu).differentiableWithinAt (by norm_num) |>.differentiableAt (Ioi_mem_nhds hu)).hasDerivAt
    have hrp : HasDerivAt (fun x : ℝ => x ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * b u ^ ((3 / 2 : ℝ) - 1)) (b u) :=
      Real.hasDerivAt_rpow_const (Or.inl hbu.ne')
    have hc : HasDerivAt φ ((3 / 2 : ℝ) * b u ^ (1 / 2 : ℝ) * deriv b u) u :=
      (hrp.comp u hbd).congr_deriv (by norm_num)
    exact hc.deriv
  have hφ_d2_eq : ∀ u, 0 < u →
      d2 φ u = (3 / 4 : ℝ) * b u ^ (1 / 2 : ℝ) * (2 * d2 b u + (deriv b u) ^ 2 / b u) := by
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
    have hd : HasDerivAt (deriv φ)
        ((3 / 4 : ℝ) * b u ^ (1 / 2 : ℝ) * (2 * d2 b u + (deriv b u) ^ 2 / b u)) u := by
      refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
      have hpow : b u ^ ((1 / 2 : ℝ) - 1) = b u ^ (1 / 2 : ℝ) / b u := by
        rw [Real.rpow_sub hbu, Real.rpow_one]
      rw [hpow]; field_simp [hbu.ne']; ring
    exact hd.deriv
  have hφ_hd3 : ∀ u ∈ Ioo 0 m,
      HasDerivAt (d2 φ)
        ((3 / 8 : ℝ) * b u ^ (-(3 / 2 : ℝ)) *
          (4 * b u ^ 2 * d3 b u + 6 * b u * deriv b u * d2 b u - deriv b u ^ 3)) u := by
    intro u hu
    have hbu := hb_pos u hu.1
    have hbd : HasDerivAt b (deriv b u) u :=
      ((hb_cd2 u hu.1).differentiableWithinAt (by norm_num) |>.differentiableAt (Ioi_mem_nhds hu.1)).hasDerivAt
    have hdbd : HasDerivAt (deriv b) (d2 b u) u :=
      (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu.1).2.2.2.2.2.2.2.1.congr_deriv
        (h7.2.2.2.2.2.2.2.2.2.2.2.2 u hu.1).2.2.2.2.2.2.2.1.deriv.symm
    have hd2bd : HasDerivAt (d2 b) (d3 b u) u :=
      (h11a.2.1 u hu).2.2.1.congr_deriv (h11a.2.1 u hu).2.2.1.deriv.symm
    have hsqrt : HasDerivAt (fun t => b t ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * b u ^ ((1 / 2 : ℝ) - 1) * deriv b u) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hbu.ne')).comp u hbd
    have hquot : HasDerivAt (fun t => (deriv b t) ^ 2 / b t)
        ((2 * deriv b u * d2 b u * b u - deriv b u ^ 2 * deriv b u) / b u ^ 2) u := by
      have hnum : HasDerivAt (fun t => deriv b t ^ 2) (2 * deriv b u * d2 b u) u := by
        exact (hdbd.pow 2).congr_deriv (by ring)
      exact (hnum.div hbd hbu.ne').congr_deriv (by ring)
    have hinner : HasDerivAt (fun t => 2 * d2 b t + (deriv b t) ^ 2 / b t)
        (2 * d3 b u + (2 * deriv b u * d2 b u * b u - deriv b u ^ 2 * deriv b u) / b u ^ 2) u :=
      (hd2bd.const_mul 2).add hquot
    have hprod := (hsqrt.const_mul (3 / 4 : ℝ)).mul hinner
    have hev : d2 φ =ᶠ[𝓝 u] fun t =>
        (3 / 4 : ℝ) * b t ^ (1 / 2 : ℝ) * (2 * d2 b t + (deriv b t) ^ 2 / b t) := by
      filter_upwards [Ioi_mem_nhds hu.1] with t ht
      exact hφ_d2_eq t ht
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    have hpow1 : b u ^ ((1 / 2 : ℝ) - 1) = b u ^ (-(3 / 2 : ℝ)) * b u := by
      rw [← Real.rpow_add_one hbu.ne']; congr 1; norm_num
    have hpow2 : b u ^ (1 / 2 : ℝ) = b u ^ (-(3 / 2 : ℝ)) * b u ^ 2 := by
      rw [← Real.rpow_natCast (b u) 2, ← Real.rpow_add hbu]; congr 1; norm_num
    rw [hpow1, hpow2]
    field_simp [hbu.ne']
    ring
  have hφ_cd3 : ContDiffOn ℝ 3 φ (Ioo 0 m) := by
    have hb_cd3 : ContDiffOn ℝ 3 b (Ioo 0 m) := h11a.1
    have hb_cont : ContinuousOn b (Ioo 0 m) := hb_cd3.continuousOn
    have hdb_cont : ContinuousOn (deriv b) (Ioo 0 m) :=
      hb_cd3.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hdb_cd2 : ContDiffOn ℝ 2 (deriv b) (Ioo 0 m) := hb_cd3.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hd2b_cd1 : ContDiffOn ℝ 1 (d2 b) (Ioo 0 m) := hdb_cd2.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hd2b_cont : ContinuousOn (d2 b) (Ioo 0 m) := hd2b_cd1.continuousOn
    have hd3b_cont : ContinuousOn (d3 b) (Ioo 0 m) :=
      hd2b_cd1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
    have hd3φ_cont : ContinuousOn (d3 φ) (Ioo 0 m) := by
      have hrp_cont : ContinuousOn (fun u => b u ^ (-(3 / 2 : ℝ))) (Ioo 0 m) :=
        hb_cont.rpow_const fun u (hu : u ∈ Ioo 0 m) => Or.inl (hb_pos u hu.1).ne'
      have hc : ContinuousOn (fun u =>
          (3 / 8 : ℝ) * b u ^ (-(3 / 2 : ℝ)) *
            (4 * b u ^ 2 * d3 b u + 6 * b u * deriv b u * d2 b u - deriv b u ^ 3)) (Ioo 0 m) :=
        (continuousOn_const.mul hrp_cont).mul
          ((((continuousOn_const.mul (hb_cont.pow 2)).mul hd3b_cont).add
            (((continuousOn_const.mul hb_cont).mul hdb_cont).mul hd2b_cont)).sub (hdb_cont.pow 3))
      exact hc.congr fun u hu => (hφ_hd3 u hu).deriv
    have hd2φ_cd1 : ContDiffOn ℝ 1 (d2 φ) (Ioo 0 m) :=
      contDiffOn_succ_of_hasDerivAt_open isOpen_Ioo
        (fun u hu => (hφ_hd3 u hu).congr_deriv (hφ_hd3 u hu).deriv.symm)
        (contDiffOn_zero.mpr hd3φ_cont)
    have hd1φ_cd1_pos : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) :=
      h11.2.1.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hd1φ_cd2 : ContDiffOn ℝ 2 (deriv φ) (Ioo 0 m) :=
      contDiffOn_succ_of_hasDerivAt_open isOpen_Ioo
        (fun u hu => ((hd1φ_cd1_pos u hu.1).differentiableWithinAt one_ne_zero |>.differentiableAt
          (Ioi_mem_nhds hu.1)).hasDerivAt)
        hd2φ_cd1
    exact contDiffOn_succ_of_hasDerivAt_open isOpen_Ioo
      (fun u hu => ((h11.2.1 u hu.1).differentiableWithinAt (by norm_num) |>.differentiableAt
        (Ioi_mem_nhds hu.1)).hasDerivAt)
      hd1φ_cd2
  have hwronsk : ∀ u ∈ Ioo 0 m,
      φ u * d3 φ u - deriv φ u * d2 φ u = (3 / 2 : ℝ) * (b u ^ 2 * d3 b u - deriv b u ^ 3) ∧
      0 ≤ φ u * d3 φ u - deriv φ u * d2 φ u := by
    intro u hu
    have hbu := hb_pos u hu.1
    have h1 : φ u * b u ^ (-(3 / 2 : ℝ)) = 1 := by
      dsimp [φ, Units.phi]
      rw [← Real.rpow_add hbu]; norm_num
    have h2 : b u ^ (1 / 2 : ℝ) * b u ^ (1 / 2 : ℝ) = b u := by
      rw [← Real.rpow_add hbu]; norm_num
    have heq : φ u * d3 φ u - deriv φ u * d2 φ u =
        (3 / 2 : ℝ) * (b u ^ 2 * d3 b u - deriv b u ^ 3) := by
      rw [show d3 φ u = deriv (d2 φ) u from rfl, (hφ_hd3 u hu).deriv, hφ_d1_eq u hu.1, hφ_d2_eq u hu.1]
      calc
        φ u * ((3 / 8 : ℝ) * b u ^ (-(3 / 2 : ℝ)) *
            (4 * b u ^ 2 * d3 b u + 6 * b u * deriv b u * d2 b u - deriv b u ^ 3)) -
          (3 / 2 : ℝ) * b u ^ (1 / 2 : ℝ) * deriv b u *
            ((3 / 4 : ℝ) * b u ^ (1 / 2 : ℝ) * (2 * d2 b u + deriv b u ^ 2 / b u))
            = (3 / 8 : ℝ) * (φ u * b u ^ (-(3 / 2 : ℝ))) *
                (4 * b u ^ 2 * d3 b u + 6 * b u * deriv b u * d2 b u - deriv b u ^ 3) -
              (9 / 8 : ℝ) * (b u ^ (1 / 2 : ℝ) * b u ^ (1 / 2 : ℝ)) * deriv b u *
                (2 * d2 b u + deriv b u ^ 2 / b u) := by ring
        _ = (3 / 8 : ℝ) * (4 * b u ^ 2 * d3 b u + 6 * b u * deriv b u * d2 b u - deriv b u ^ 3) -
              (9 / 8 : ℝ) * b u * deriv b u * (2 * d2 b u + deriv b u ^ 2 / b u) := by
            rw [h1, h2, mul_one]
        _ = (3 / 2 : ℝ) * (b u ^ 2 * d3 b u - deriv b u ^ 3) := by
            field_simp [hbu.ne']; ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have h11bu := (h11b u hu).2.2.2.2
    linarith
  -- 6. AntitoneOn ratio (Ioc 0 1)
  have hratio_anti : AntitoneOn ratio (Ioc 0 1) := by
    let Rφ : ℝ → ℝ := fun u => -d2 φ u / φ u
    let Qφ : ℝ → ℝ := fun u => φ u / u
    have hRφ_anti : AntitoneOn Rφ (Ioo 0 m) := by
      have hRφ_hd : ∀ u ∈ Ioo 0 m,
          HasDerivAt Rφ (-(φ u * d3 φ u - deriv φ u * d2 φ u) / φ u ^ 2) u := by
        intro u hu
        have hφ_pos : 0 < φ u := (h11.2.2.2.2.2.1 u hu.1).2.1
        have hφ_d : HasDerivAt φ (deriv φ u) u :=
          ((h11.2.1 u hu.1).differentiableWithinAt (by norm_num) |>.differentiableAt (Ioi_mem_nhds hu.1)).hasDerivAt
        have hd2_d : HasDerivAt (fun t => -d2 φ t) (-d3 φ u) u :=
          ((hφ_hd3 u hu).congr_deriv (hφ_hd3 u hu).deriv.symm).neg
        exact (hd2_d.div hφ_d hφ_pos.ne').congr_deriv (by ring)
      refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 m)
        (fun u hu => (hRφ_hd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hRφ_hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      have huI : u ∈ Ioo 0 m := interior_subset hu
      rw [(hRφ_hd u huI).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hwronsk u huI).2) (sq_nonneg _)
    have hQφ_anti : AntitoneOn Qφ (Ioi 0) := by
      intro u₁ hu₁ u₂ hu₂ hle
      have h1 : 0 < u₁ := hu₁
      have h2 : 0 < u₂ := hu₂
      have hconc : ConcaveOn ℝ (Ici 0) φ := h11.2.2.2.1
      have hφ0 : φ 0 = 0 := h11.2.2.2.2.1
      set θ : ℝ := u₁ / u₂
      have hθ0 : 0 ≤ θ := div_nonneg h1.le h2.le
      have hθ1 : θ ≤ 1 := (div_le_one h2).mpr hle
      have hcomb := hconc.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr h2.le) (sub_nonneg.mpr hθ1) hθ0 (by ring)
      have hpt : (1 - θ) • (0 : ℝ) + θ • u₂ = u₁ := by
        simp only [smul_eq_mul, mul_zero, zero_add, θ]; exact div_mul_cancel₀ u₁ h2.ne'
      rw [hpt, hφ0, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hcomb
      dsimp [Qφ]
      rw [div_le_div_iff₀ h2 h1]
      have hmul : u₁ * φ u₂ ≤ u₂ * φ u₁ := by
        have := mul_le_mul_of_nonneg_left hcomb h2.le
        have hrew : u₂ * (θ * φ u₂) = u₁ * φ u₂ := by
          calc
            u₂ * (θ * φ u₂) = (θ * u₂) * φ u₂ := by ring
            _ = u₁ * φ u₂ := by rw [div_mul_cancel₀ u₁ h2.ne']
        linarith
      linarith
    have hratio_fac : ∀ u ∈ Ioo 0 m, u ∈ Ioc (0 : ℝ) 1 →
        ratio u = (4 / 3 : ℝ) * Rφ u * Qφ u ^ (2 / 3 : ℝ) := by
      intro u huI hu1
      have hbu := hb_pos u huI.1
      have hφ_pos : 0 < φ u := (h11.2.2.2.2.2.1 u huI.1).2.1
      dsimp [ratio, Rφ, Qφ]
      unfold Units.v Units.vStar
      rw [ite_eq_left hu1, hφ_d2_eq u huI.1, Real.div_rpow hφ_pos.le huI.1.le]
      have hpow : φ u ^ (2 / 3 : ℝ) / φ u = (b u ^ (1 / 2 : ℝ))⁻¹ := by
        have hφ_eq : φ u = b u ^ (3 / 2 : ℝ) := rfl
        rw [hφ_eq, ← Real.rpow_mul hbu.le, show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num,
          Real.rpow_one]
        have hb32 : b u ^ (3 / 2 : ℝ) = b u * b u ^ (1 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hbu, Real.rpow_one]
        rw [hb32, div_mul_eq_div_div, div_self hbu.ne', one_div]
      calc
        (-2 * d2 b u - deriv b u ^ 2 / b u) / u ^ (2 / 3 : ℝ)
            = (4 / 3 : ℝ) * (-(3 / 4 : ℝ) * (2 * d2 b u + deriv b u ^ 2 / b u)) *
                (b u ^ (1 / 2 : ℝ) * (b u ^ (1 / 2 : ℝ))⁻¹) / u ^ (2 / 3 : ℝ) := by
              rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hbu (1 / 2 : ℝ)).ne']; ring
        _ = (4 / 3 : ℝ) * (-((3 / 4 : ℝ) * b u ^ (1 / 2 : ℝ) *
                (2 * d2 b u + deriv b u ^ 2 / b u)) / φ u) *
              (φ u ^ (2 / 3 : ℝ) / u ^ (2 / 3 : ℝ)) := by
              rw [← hpow]; ring
    intro u₁ hu₁ u₂ hu₂ hle
    by_cases hu₂m : u₂ < m
    · have hu₁I : u₁ ∈ Ioo 0 m := ⟨hu₁.1, lt_of_le_of_lt hle hu₂m⟩
      have hu₂I : u₂ ∈ Ioo 0 m := ⟨hu₂.1, hu₂m⟩
      rw [hratio_fac u₁ hu₁I hu₁, hratio_fac u₂ hu₂I hu₂]
      have hR_le : Rφ u₂ ≤ Rφ u₁ := hRφ_anti hu₁I hu₂I hle
      have hR2_nn : 0 ≤ Rφ u₂ := by
        dsimp [Rφ]
        have hφ_pos : 0 < φ u₂ := (h11.2.2.2.2.2.1 u₂ hu₂.1).2.1
        have hd2_np : d2 φ u₂ ≤ 0 := by
          rw [hφ_d2_eq u₂ hu₂.1]
          have h11u := (h11.2.2.2.2.2.1 u₂ hu₂.1).2.2.2.1
          have hneg : 2 * d2 b u₂ + deriv b u₂ ^ 2 / b u₂ ≤ 0 := by
            linarith [sq_nonneg ‖deriv (raw.Z h) u₂‖]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (hb_pos u₂ hu₂.1).le _)) hneg
        exact div_nonneg (neg_nonneg.mpr hd2_np) hφ_pos.le
      have hQ_le : Qφ u₂ ^ (2 / 3 : ℝ) ≤ Qφ u₁ ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow
          (div_nonneg (h11.2.2.2.2.2.1 u₂ hu₂.1).2.1.le hu₂.1.le)
          (hQφ_anti hu₁.1 hu₂.1 hle) (by norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by norm_num)) hQ_le
        (Real.rpow_nonneg (div_nonneg (h11.2.2.2.2.2.1 u₂ hu₂.1).2.1.le hu₂.1.le) _)
        (mul_nonneg (by norm_num) (hR2_nn.trans hR_le))
    · push Not at hu₂m
      have h0 : ratio u₂ = 0 := by
        dsimp [ratio]; unfold Units.v; rw [ite_eq_left hu₂, hvStar_zero u₂ hu₂m, zero_div]
      rw [h0]
      exact (hmaj_Ioc u₁ hu₁).2
  exact ⟨hvStar_cont, hvStar_nn, hvStar_zero, hmaj_Ioc, hratio_cont, hratio_anti, hφ_cd3, hwronsk⟩

end
end LiebOxford.Blueprint.C0.Y
