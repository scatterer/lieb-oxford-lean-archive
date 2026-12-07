import LO_T2_Statement
import LO_C0_Y_Helpers
import LO_C0_Z_Tail
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Helpers for the observation-centred Theorem 2

Six lemmas moved verbatim (proofs unchanged) from the certified Theorem 2 cluster C so that
the observation-centred proof does not depend on any `LO_T2_C_*` module:
`nu_ball_eq`, `nu_ball_toReal`, `nu_ball_lt_top` (from `LO_T2_C_Helpers`, Neon),
`blichfeldtWeight_integrates`, `greedyKeep_comb` with its private recursion lemmas
(from `LO_T2_C_Packing`, Neon), `integral_sqrt_mul_sqrt_le` (from `LO_T2_C_Sobolev`, Neon).
Chair, 30 Nov 2026, after Neon's statement audit (LEAN_STMT_AUDIT_20261129, Finding 1).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Gradient BigOperators Classical
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.C0.Y (c_cubed_pos c_cubed_mul_four_pi integral_raw_eq_real
  integrable_raw_iff raw_space_eq)
open LiebOxford.Blueprint.T2

namespace LiebOxford.Blueprint.T2O.Helpers

noncomputable section

local notation "ν" => Units.raw.space

theorem nu_ball_eq {x : R3} {r : ℝ} (hr : 0 ≤ r) :
    ν (Metric.ball x r) = ENNReal.ofReal (r ^ 3) := by
  rw [raw_space_eq, smul_apply, smul_eq_mul, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3),
    ← ENNReal.ofReal_mul c_cubed_pos.le]
  congr 1
  have hc3 := c_cubed
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    c ^ 3 * (r ^ 3 * (Real.pi * 4 / 3)) = (c ^ 3 * (4 / 3 * Real.pi)) * r ^ 3 := by ring
    _ = ((3 / (4 * Real.pi)) * (4 / 3 * Real.pi)) * r ^ 3 := by rw [hc3]
    _ = r ^ 3 := by field_simp [hpi]

theorem nu_ball_toReal {x : R3} {r : ℝ} (hr : 0 ≤ r) :
    (ν (Metric.ball x r)).toReal = r ^ 3 := by
  rw [nu_ball_eq hr, ENNReal.toReal_ofReal (pow_nonneg hr 3)]

theorem nu_ball_lt_top (x : R3) (r : ℝ) : ν (Metric.ball x r) < ⊤ := by
  rw [raw_space_eq, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

theorem integral_sqrt_mul_sqrt_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha_nn : ∀ x, 0 ≤ a x) (hb_nn : ∀ x, 0 ≤ b x)
    (ha : Integrable a μ) (hb : Integrable b μ) :
    Integrable (fun x => Real.sqrt (a x) * Real.sqrt (b x)) μ ∧
    (∫ x, Real.sqrt (a x) * Real.sqrt (b x) ∂μ) ≤
      Real.sqrt (∫ x, a x ∂μ) * Real.sqrt (∫ x, b x ∂μ) := by
  have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (a x) * Real.sqrt (b x)) μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hb.aestronglyMeasurable)
  have hint : Integrable (fun x => Real.sqrt (a x) * Real.sqrt (b x)) μ := by
    refine ((ha.add hb).div_const 2).mono' hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hsq := sq_nonneg (Real.sqrt (a x) - Real.sqrt (b x))
    have h1 : Real.sqrt (a x) ^ 2 = a x := Real.sq_sqrt (ha_nn x)
    have h2 : Real.sqrt (b x) ^ 2 = b x := Real.sq_sqrt (hb_nn x)
    dsimp only [Pi.add_apply]
    nlinarith
  refine ⟨hint, ?_⟩
  set A := ∫ x, a x ∂μ
  set B := ∫ x, b x ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg ha_nn
  have hB_nn : 0 ≤ B := integral_nonneg hb_nn
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hae : a =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg ha_nn ha).mp hA0.symm
    have hz : (∫ x, Real.sqrt (a x) * Real.sqrt (b x) ∂μ) = 0 :=
      integral_eq_zero_of_ae (hae.mono fun x hx => by have hax : a x = 0 := hx; simp [hax])
    rw [hz, ← hA0, Real.sqrt_zero, zero_mul]
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hae : b =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hb_nn hb).mp hB0.symm
      have hz : (∫ x, Real.sqrt (a x) * Real.sqrt (b x) ∂μ) = 0 :=
        integral_eq_zero_of_ae (hae.mono fun x hx => by have hbx : b x = 0 := hx; simp [hbx])
      rw [hz, ← hB0, Real.sqrt_zero, mul_zero]
    · have hexp : ∀ x, (Real.sqrt B * Real.sqrt (a x) - Real.sqrt A * Real.sqrt (b x)) ^ 2 =
          B * a x + A * b x - 2 * Real.sqrt A * Real.sqrt B * (Real.sqrt (a x) * Real.sqrt (b x)) := by
        intro x
        have h1 : (Real.sqrt B * Real.sqrt (a x)) ^ 2 = B * a x := by
          rw [mul_pow, Real.sq_sqrt hB_nn, Real.sq_sqrt (ha_nn x)]
        have h2 : (Real.sqrt A * Real.sqrt (b x)) ^ 2 = A * b x := by
          rw [mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt (hb_nn x)]
        nlinarith
      have hsq_nn : 0 ≤ ∫ x, (B * a x + A * b x -
          2 * Real.sqrt A * Real.sqrt B * (Real.sqrt (a x) * Real.sqrt (b x))) ∂μ :=
        integral_nonneg fun x => by rw [← hexp x]; exact sq_nonneg _
      have hsum_int : Integrable (fun x => B * a x + A * b x) μ :=
        (ha.const_mul B).add (hb.const_mul A)
      rw [integral_sub hsum_int (hint.const_mul (2 * Real.sqrt A * Real.sqrt B)),
        integral_add (ha.const_mul B) (hb.const_mul A),
        integral_const_mul, integral_const_mul, integral_const_mul] at hsq_nn
      have hsqAB : A * B = (Real.sqrt A * Real.sqrt B) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
      have hpos : 0 < 2 * Real.sqrt A * Real.sqrt B :=
        mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hA_pos)) (Real.sqrt_pos.mpr hB_pos)
      nlinarith [hsq_nn, hsqAB, hpos]

theorem blichfeldtWeight_integrates {R : ℝ} (hR : 0 < R) :
    Integrates ν (blichfeldtWeight R) ((2 / 5) * R ^ 3) := by
  have hrew : blichfeldtWeight R =
      (Metric.ball (0 : R3) R).indicator (fun v : R3 => 1 - ‖v‖ ^ 2 / R ^ 2) := by
    ext v
    unfold blichfeldtWeight
    rw [ite_eq_left hR]
    by_cases hv : v ∈ Metric.ball (0 : R3) R
    · rw [indicator_of_mem hv]
      have hlt : ‖v‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hv
      have hsq : ‖v‖ ^ 2 / R ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hR)).mpr
        (pow_lt_pow_left₀ hlt (norm_nonneg v) (by norm_num))
      exact max_eq_left (by linarith)
    · rw [indicator_of_notMem hv]
      have hge : R ≤ ‖v‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hv
      have hsq : 1 ≤ ‖v‖ ^ 2 / R ^ 2 := (one_le_div (sq_pos_of_pos hR)).mpr
        (pow_le_pow_left₀ hR.le hge 2)
      exact max_eq_right (by linarith)
  have hcont : Continuous (fun v : R3 => 1 - ‖v‖ ^ 2 / R ^ 2) := by fun_prop
  have hint_on : IntegrableOn (fun v : R3 => 1 - ‖v‖ ^ 2 / R ^ 2) (Metric.ball (0 : R3) R) volume :=
    LiebOxford.integrableOn_ball_of_continuous hcont 0 R
  have hint_vol : Integrable (blichfeldtWeight R) volume := by
    rw [hrew]; exact (integrable_indicator_iff measurableSet_ball).mpr hint_on
  refine ⟨integrable_raw_iff.mpr hint_vol, ?_⟩
  rw [integral_raw_eq_real, hrew, integral_indicator measurableSet_ball,
    LiebOxford.integral_ball_polar_R3 hR.le hint_on]
  have hsph : (∫ r in (0 : ℝ)..R, r ^ 2 *
      ∫ ω : Metric.sphere (0 : R3) 1, (1 - ‖r • ω.1‖ ^ 2 / R ^ 2) ∂LiebOxford.unitSphereMeasure) =
      ∫ r in (0 : ℝ)..R, (r ^ 2 - r ^ 4 / R ^ 2) := by
    refine intervalIntegral.integral_congr fun r _ => ?_
    have hconst : (fun ω : Metric.sphere (0 : R3) 1 => 1 - ‖r • ω.1‖ ^ 2 / R ^ 2) =
        fun _ => 1 - r ^ 2 / R ^ 2 := by
      ext ω
      rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere ω, mul_one, sq_abs]
    rw [hconst, integral_const, probReal_univ, one_smul]
    ring
  rw [hsph, intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable 0 R)
      (((continuous_pow 4).div_const (R ^ 2)).intervalIntegrable 0 R),
    intervalIntegral.integral_div, integral_pow, integral_pow]
  have hcalc : c ^ 3 * (4 * Real.pi * ((R ^ (2 + 1) - 0 ^ (2 + 1)) / (2 + 1) -
      (R ^ (4 + 1) - 0 ^ (4 + 1)) / (4 + 1) / R ^ 2)) = (2 / 5) * R ^ 3 := by
    have hmul : c ^ 3 * (4 * Real.pi) = 3 := c_cubed_mul_four_pi
    calc
      c ^ 3 * (4 * Real.pi * ((R ^ (2 + 1) - 0 ^ (2 + 1)) / (2 + 1) -
          (R ^ (4 + 1) - 0 ^ (4 + 1)) / (4 + 1) / R ^ 2))
          = (c ^ 3 * (4 * Real.pi)) * ((R ^ 3 / 3) - (R ^ 5 / 5 / R ^ 2)) := by norm_num; ring
      _ = 3 * ((R ^ 3 / 3) - (R ^ 5 / 5 / R ^ 2)) := by rw [hmul]
      _ = (2 / 5) * R ^ 3 := by field_simp [hR.ne']; ring
  exact hcalc

/-! ### Part 2: Pure combinatorial greedy separation and Blichfeldt pointwise sum ≤ 1 -/

private def greedyStep {N : ℕ} (X : Config N) (S : Finset (Fin N)) (r : ℝ)
    (kept : Finset (Fin N)) (i : Fin N) : Finset (Fin N) := by
  classical
  exact if i ∈ S ∧ (∀ j ∈ kept, 2 * r ≤ ‖X i - X j‖) then insert i kept else kept

private lemma greedyKeep_foldl_inv {N : ℕ} (X : Config N) (S : Finset (Fin N)) (r : ℝ) :
    ∀ (L : List (Fin N)) (init : Finset (Fin N)),
      L.Pairwise (· < ·) →
      init ⊆ S →
      (∀ a ∈ init, ∀ b ∈ init, a ≠ b → 2 * r ≤ ‖X a - X b‖) →
      (∀ a ∈ init, ∀ b ∈ L, a < b) →
      let res := L.foldl (greedyStep X S r) init
      init ⊆ res ∧ res ⊆ S ∧
      (∀ a ∈ res, ∀ b ∈ res, a ≠ b → 2 * r ≤ ‖X a - X b‖) ∧
      (∀ i ∈ L, i ∈ S → i ∉ res → ∃ p ∈ res, p < i ∧ ‖X i - X p‖ < 2 * r) := by
  intro L
  induction L with
  | nil =>
    intro init _ hS hsep _
    exact ⟨Finset.Subset.refl _, hS, hsep, fun i hi => absurd hi (by simp)⟩
  | cons a tl ih =>
    intro init hpw hS hsep hlt
    rw [List.pairwise_cons] at hpw
    dsimp only [List.foldl_cons]
    set init' := greedyStep X S r init a
    have hinit'_sub : init ⊆ init' := by
      dsimp [init', greedyStep]; split_ifs
      · exact Finset.subset_insert a init
      · exact Finset.Subset.refl _
    have hinit'_S : init' ⊆ S := by
      dsimp [init', greedyStep]; split_ifs with hcond
      · exact Finset.insert_subset hcond.1 hS
      · exact hS
    have hinit'_sep : ∀ x ∈ init', ∀ y ∈ init', x ≠ y → 2 * r ≤ ‖X x - X y‖ := by
      dsimp [init', greedyStep]; split_ifs with hcond
      · intro x hx y hy hne
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hne
        · exact hcond.2 y hy
        · rw [norm_sub_rev]; exact hcond.2 x hx
        · exact hsep x hx y hy hne
      · exact hsep
    have hinit'_lt : ∀ x ∈ init', ∀ b ∈ tl, x < b := by
      dsimp [init', greedyStep]; split_ifs
      · intro x hx b hb
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact hpw.1 b hb
        · exact hlt x hx b (List.mem_cons_of_mem a hb)
      · intro x hx b hb
        exact hlt x hx b (List.mem_cons_of_mem a hb)
    obtain ⟨hsub_res, hres_S, hres_sep, hres_tl⟩ := ih init' hpw.2 hinit'_S hinit'_sep hinit'_lt
    refine ⟨hinit'_sub.trans hsub_res, hres_S, hres_sep, ?_⟩
    intro i hi hiS hiNot
    rw [List.mem_cons] at hi
    rcases hi with rfl | hitl
    · dsimp [init', greedyStep] at hsub_res hiNot
      by_cases hcond : i ∈ S ∧ ∀ j ∈ init, 2 * r ≤ ‖X i - X j‖
      · rw [ite_eq_left hcond] at hsub_res hiNot
        exact absurd (hsub_res (Finset.mem_insert_self i init)) hiNot
      · push Not at hcond
        obtain ⟨p, hp_init, hp_lt⟩ := hcond hiS
        exact ⟨p, hsub_res (hinit'_sub hp_init), hlt p hp_init i List.mem_cons_self, hp_lt⟩
    · exact hres_tl i hitl hiS hiNot

theorem greedyKeep_comb {N : ℕ} (X : Config N) (S : Finset (Fin N)) {r : ℝ} (hr : 0 < r) :
    let I := greedyKeep X S r
    I ⊆ S ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 2 * r ≤ ‖X i - X j‖) ∧
    (∀ i ∈ S, i ∉ I → ∃ p ∈ I, p < i ∧ ‖X i - X p‖ < 2 * r) ∧
    (∀ y : R3, (∑ i ∈ I, blichfeldtWeight (Real.sqrt 2 * r) (y - X i)) ≤ 1) := by
  have hpw : (List.ofFn (fun i : Fin N => i)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact Fin.mk_lt_mk.mpr hij
  have hinv := greedyKeep_foldl_inv X S r (List.ofFn (fun i : Fin N => i)) ∅ hpw
    (Finset.empty_subset _) (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
  have hI_eq : greedyKeep X S r =
      (List.ofFn (fun i : Fin N => i)).foldl (greedyStep X S r) ∅ := by
    unfold greedyKeep greedyStep
    rfl
  rw [hI_eq]
  refine ⟨hinv.2.1, hinv.2.2.1, fun i hiS hiNot =>
    hinv.2.2.2 i (List.mem_ofFn.mpr ⟨i, rfl⟩) hiS hiNot, ?_⟩
  -- Pointwise Blichfeldt sum ≤ 1
  intro y
  set I := (List.ofFn (fun i : Fin N => i)).foldl (greedyStep X S r) ∅
  set R : ℝ := Real.sqrt 2 * r
  have hR_pos : 0 < R := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hr
  have hR2 : R ^ 2 = 2 * r ^ 2 := by
    dsimp [R]; rw [mul_pow, Real.sq_sqrt zero_le_two]
  set J := I.filter (fun i => ‖y - X i‖ < R)
  have hsum_eq : (∑ i ∈ I, blichfeldtWeight R (y - X i)) =
      (J.card : ℝ) - (∑ i ∈ J, ‖y - X i‖ ^ 2) / R ^ 2 := by
    have hfilter : (∑ i ∈ I, blichfeldtWeight R (y - X i)) =
        ∑ i ∈ J, blichfeldtWeight R (y - X i) := by
      rw [← Finset.sum_filter_add_sum_filter_not I (fun i => ‖y - X i‖ < R)]
      have hzero : (∑ i ∈ I.filter (fun i => ¬ ‖y - X i‖ < R), blichfeldtWeight R (y - X i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hge : R ≤ ‖y - X i‖ := not_lt.mp (Finset.mem_filter.mp hi).2
        unfold blichfeldtWeight
        rw [ite_eq_left hR_pos]
        exact max_eq_right (sub_nonpos.mpr ((one_le_div (sq_pos_of_pos hR_pos)).mpr
          (pow_le_pow_left₀ hR_pos.le hge 2)))
      rw [hzero, add_zero]
    rw [hfilter]
    have hinner : ∀ i ∈ J, blichfeldtWeight R (y - X i) = 1 - ‖y - X i‖ ^ 2 / R ^ 2 := by
      intro i hi
      have hlt : ‖y - X i‖ < R := (Finset.mem_filter.mp hi).2
      unfold blichfeldtWeight
      rw [ite_eq_left hR_pos]
      exact max_eq_left (sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hR_pos)).mpr
        (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2)))
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← Finset.sum_div]
  rw [hsum_eq]
  rcases eq_or_ne J.card 0 with hcard0 | hcard_ne
  · have hemp : J = ∅ := Finset.card_eq_zero.mp hcard0
    simp [hemp]
  · have hn_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard_ne)
    -- Double-sum identity: ∑_{i,j∈J} ‖X i - X j‖² = 2|J| ∑_{i∈J} ‖X i - y‖² - 2 ‖∑_{i∈J} (X i - y)‖²
    have hdouble_ub : (∑ i ∈ J, ∑ j ∈ J, ‖X i - X j‖ ^ 2) ≤
        2 * (J.card : ℝ) * ∑ i ∈ J, ‖y - X i‖ ^ 2 := by
      have hid : (∑ i ∈ J, ∑ j ∈ J, ‖X i - X j‖ ^ 2) =
          2 * (J.card : ℝ) * (∑ i ∈ J, ‖y - X i‖ ^ 2) - 2 * ‖∑ i ∈ J, (X i - y)‖ ^ 2 := by
        have hterm : ∀ i j : Fin N, ‖X i - X j‖ ^ 2 =
            ‖y - X i‖ ^ 2 + ‖y - X j‖ ^ 2 - 2 * inner ℝ (X i - y) (X j - y) := by
          intro i j
          have hsub : X i - X j = (X i - y) - (X j - y) := by abel
          rw [hsub, norm_sub_sq_real, norm_sub_rev (X i) y, norm_sub_rev (X j) y]
          ring
        simp_rw [hterm]
        have h1 : (∑ i ∈ J, ∑ j ∈ J, (‖y - X i‖ ^ 2 + ‖y - X j‖ ^ 2 -
              2 * inner ℝ (X i - y) (X j - y))) =
            (∑ i ∈ J, ∑ _j ∈ J, ‖y - X i‖ ^ 2) + (∑ _i ∈ J, ∑ j ∈ J, ‖y - X j‖ ^ 2) -
            2 * ∑ i ∈ J, ∑ j ∈ J, inner ℝ (X i - y) (X j - y) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h1]
        have ha : (∑ i ∈ J, ∑ _j ∈ J, ‖y - X i‖ ^ 2) = (J.card : ℝ) * ∑ i ∈ J, ‖y - X i‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        have hb : (∑ _i ∈ J, ∑ j ∈ J, ‖y - X j‖ ^ 2) = (J.card : ℝ) * ∑ j ∈ J, ‖y - X j‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        have hc : (∑ i ∈ J, ∑ j ∈ J, inner ℝ (X i - y) (X j - y)) = ‖∑ i ∈ J, (X i - y)‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          exact Finset.sum_congr rfl fun i _ => (inner_sum _ _ _).symm
        rw [ha, hb, hc]
        ring
      rw [hid]
      nlinarith [sq_nonneg ‖∑ i ∈ J, (X i - y)‖]
    -- Lower bound from 2r-separation: 2 R² |J| (|J| - 1) ≤ ∑_{i,j∈J} ‖X i - X j‖²
    have hdouble_lb : 2 * R ^ 2 * (J.card : ℝ) * ((J.card : ℝ) - 1) ≤
        ∑ i ∈ J, ∑ j ∈ J, ‖X i - X j‖ ^ 2 := by
      have hterm_lb : ∀ i ∈ J, ∀ j ∈ J,
          (if i = j then (0 : ℝ) else 2 * R ^ 2) ≤ ‖X i - X j‖ ^ 2 := by
        intro i hi j hj
        split_ifs with heq
        · positivity
        · have hsep := hinv.2.2.1 i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 heq
          have hsq : (2 * r) ^ 2 ≤ ‖X i - X j‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsep 2
          linarith [hR2]
      have hsum_lb := Finset.sum_le_sum fun i hi =>
        Finset.sum_le_sum fun j hj => hterm_lb i hi j hj
      refine le_trans ?_ hsum_lb
      have hcalc : (∑ i ∈ J, ∑ j ∈ J, if i = j then (0 : ℝ) else 2 * R ^ 2) =
          2 * R ^ 2 * (J.card : ℝ) * ((J.card : ℝ) - 1) := by
        have hinner : ∀ i ∈ J, (∑ j ∈ J, if i = j then (0 : ℝ) else 2 * R ^ 2) =
            ((J.card : ℝ) - 1) * (2 * R ^ 2) := by
          intro i hi
          rw [← Finset.add_sum_erase _ _ hi, ite_eq_left rfl, zero_add]
          have hcongr : ∀ j ∈ J.erase i, (if i = j then (0 : ℝ) else 2 * R ^ 2) = 2 * R ^ 2 := by
            intro j hj; exact ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hj))
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.one_le_card.mpr ⟨i, hi⟩), Nat.cast_one]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hcalc]
    have hcomb : 2 * R ^ 2 * (J.card : ℝ) * ((J.card : ℝ) - 1) ≤
        2 * (J.card : ℝ) * ∑ i ∈ J, ‖y - X i‖ ^ 2 := le_trans hdouble_lb hdouble_ub
    have hdiv : (J.card : ℝ) - 1 ≤ (∑ i ∈ J, ‖y - X i‖ ^ 2) / R ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hR_pos)]
      have h2n : 0 < 2 * (J.card : ℝ) := by positivity
      nlinarith
    linarith

/-! ### Part 3: Joint Borel measurability of `goodIndices` and `keptIndices` -/

end

end LiebOxford.Blueprint.T2O.Helpers
