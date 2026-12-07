import LO_T2_Statement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Certified Rational Enclosure of the Unit-Volume Sphere Radius `c`

Proves Machin's identity `π = 16 arctan(1/5) - 4 arctan(1/239)`, the even alternating
Gregory-series brackets for `arctan`, and the strict upper bound
`c = (3 / (4 π))^(1/3) < 620350490899400017 / 10 ^ 18`.
-/

open Set MeasureTheory
open LiebOxford.Blueprint.C0

namespace LiebOxford.Blueprint.T2.A

noncomputable section

private theorem rpow_third_lt_of_lt_cube {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x < y ^ 3) : x ^ (1 / 3 : ℝ) < y := by
  have h1 := Real.rpow_lt_rpow hx hxy (by norm_num : (0 : ℝ) < 1 / 3)
  rw [← Real.rpow_natCast y 3, ← Real.rpow_mul hy] at h1
  norm_num at h1
  exact h1

private theorem tan_add_eq {x y : ℝ} (hcx : Real.cos x ≠ 0) (hcy : Real.cos y ≠ 0)
    (hden : 1 - Real.tan x * Real.tan y ≠ 0) :
    Real.tan (x + y) = (Real.tan x + Real.tan y) / (1 - Real.tan x * Real.tan y) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    Real.sin_add, Real.cos_add]
  have hcxy : Real.cos x * Real.cos y - Real.sin x * Real.sin y ≠ 0 := by
    intro h
    apply hden
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcx, hcy]
    linarith
  field_simp [hcx, hcy, hcxy]

private theorem tan_sub_eq {x y : ℝ} (hcx : Real.cos x ≠ 0) (hcy : Real.cos y ≠ 0)
    (hden : 1 + Real.tan x * Real.tan y ≠ 0) :
    Real.tan (x - y) = (Real.tan x - Real.tan y) / (1 + Real.tan x * Real.tan y) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    Real.sin_sub, Real.cos_sub]
  have hcxy : Real.cos x * Real.cos y + Real.sin x * Real.sin y ≠ 0 := by
    intro h
    apply hden
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcx, hcy]
    linarith
  field_simp [hcx, hcy, hcxy]

private theorem machin_identity :
    Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  set a := Real.arctan (1 / 5)
  set b := Real.arctan (1 / 239)
  have ha_pos : 0 < a := Real.arctan_pos.mpr (by norm_num)
  have hb_pos : 0 < b := Real.arctan_pos.mpr (by norm_num)
  have hb_lt_a : b < a := Real.arctan_strictMono (by norm_num)
  have ha_lt_pi4 : a < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  have hcos_a : Real.cos a ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hcos_b : Real.cos b ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have htan_a : Real.tan a = 1 / 5 := Real.tan_arctan _
  have htan_b : Real.tan b = 1 / 239 := Real.tan_arctan _
  have htan_2a : Real.tan (2 * a) = 5 / 12 := by
    rw [two_mul, tan_add_eq hcos_a hcos_a (by rw [htan_a]; norm_num), htan_a]
    norm_num
  have h2a_lt_pi4 : 2 * a < Real.pi / 4 := by
    have hlt : Real.tan (2 * a) < Real.tan (Real.pi / 4) := by
      rw [htan_2a, Real.tan_pi_div_four]; norm_num
    by_contra hge
    push Not at hge
    have hmem1 : Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmem2 : 2 * a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    exact hlt.not_ge (Real.strictMonoOn_tan.monotoneOn hmem1 hmem2 hge)
  have hcos_2a : Real.cos (2 * a) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have htan_4a : Real.tan (4 * a) = 120 / 119 := by
    rw [show (4 : ℝ) * a = 2 * a + 2 * a by ring,
      tan_add_eq hcos_2a hcos_2a (by rw [htan_2a]; norm_num), htan_2a]
    norm_num
  have hcos_4a : Real.cos (4 * a) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have htan_diff : Real.tan (4 * a - b) = 1 := by
    rw [tan_sub_eq hcos_4a hcos_b (by rw [htan_4a, htan_b]; norm_num), htan_4a, htan_b]
    norm_num
  have hdiff_eq : 4 * a - b = Real.pi / 4 := by
    have h1 := Real.arctan_tan (x := 4 * a - b) (by linarith [Real.pi_pos]) (by linarith)
    rw [htan_diff, Real.arctan_one] at h1
    exact h1.symm
  linarith

private theorem integral_pow_div_one_add_sq_pos (m : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < ∫ t in (0 : ℝ)..x, t ^ (2 * m) / (1 + t ^ 2) := by
  let f : ℝ → ℝ := fun t => t ^ (2 * m) / (1 + t ^ 2)
  have hf_cont : Continuous f := by
    dsimp [f]
    exact (continuous_pow (2 * m)).div (continuous_const.add (continuous_pow 2))
      (fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne')
  have hsplit : (∫ t in (0 : ℝ)..x, f t) =
      (∫ t in (0 : ℝ)..(x / 2), f t) + (∫ t in (x / 2)..x, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..(x / 2), f t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t ht => by
      dsimp [f]
      have ht0 : 0 ≤ t := ht.1
      positivity)
  set c0 : ℝ := (x / 2) ^ (2 * m) / (1 + x ^ 2)
  have hc0_pos : 0 < c0 := div_pos (pow_pos (by linarith) _) (by positivity)
  have h2 : (x - x / 2) * c0 ≤ ∫ t in (x / 2)..x, f t := by
    have hconst : (∫ _ in (x / 2)..x, c0) = (x - x / 2) * c0 := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _) ?_
    intro t ht
    dsimp [f, c0]
    have hnum : (x / 2) ^ (2 * m) ≤ t ^ (2 * m) := pow_le_pow_left₀ (by linarith) ht.1 _
    have hden : 1 + t ^ 2 ≤ 1 + x ^ 2 := by
      have : t ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2
      linarith
    exact (div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) (by positivity) hden).trans
      (div_le_div_of_nonneg_right hnum (by positivity))
  have hprod : 0 < (x - x / 2) * c0 := mul_pos (by linarith) hc0_pos
  linarith

private theorem arctan_brackets {x : ℝ} (hx0 : 0 < x) {n : ℕ} (hn : Even n) :
    arctanPartial x n < Real.arctan x ∧
      Real.arctan x < arctanPartial x n + x ^ (2 * n + 1) / (2 * n + 1) := by
  have hden_ne : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  have harc : Real.arctan x = ∫ t in (0 : ℝ)..x, (1 + t ^ 2)⁻¹ := by
    have hcont : Continuous (fun t : ℝ => 1 / (1 + t ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_pow 2)) hden_ne
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => Real.hasDerivAt_arctan t) (hcont.intervalIntegrable 0 x)
    rw [Real.arctan_zero, sub_zero] at h
    simpa only [one_div] using h.symm
  have hpart : arctanPartial x n =
      ∫ t in (0 : ℝ)..x, ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * t ^ (2 * j) := by
    rw [intervalIntegral.integral_finsetSum]
    · unfold arctanPartial
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
        sub_zero, mul_div_assoc]
      norm_cast
    · intro j _
      exact (continuous_const.mul (continuous_pow (2 * j))).intervalIntegrable 0 x
  have hgeom (t : ℝ) :
      (1 + t ^ 2)⁻¹ - (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * t ^ (2 * j)) =
        t ^ (2 * n) / (1 + t ^ 2) := by
    have h1 : (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * t ^ (2 * j)) * (1 + t ^ 2) =
        1 - t ^ (2 * n) := by
      have hsum : (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * t ^ (2 * j)) =
          ∑ j ∈ Finset.range n, (-t ^ 2) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_mul, ← mul_pow, neg_one_mul]
      rw [hsum]
      have hg := geom_sum_mul (-t ^ 2) n
      have heven : (-t ^ 2) ^ n = t ^ (2 * n) := by
        rw [neg_eq_neg_one_mul, mul_pow, hn.neg_one_pow, one_mul, pow_mul]
      rw [heven] at hg
      linarith
    have hden : 1 + t ^ 2 ≠ 0 := hden_ne t
    field_simp [hden]
    linarith
  have hdiff : Real.arctan x - arctanPartial x n =
      ∫ t in (0 : ℝ)..x, t ^ (2 * n) / (1 + t ^ 2) := by
    rw [harc, hpart, ← intervalIntegral.integral_sub]
    · exact intervalIntegral.integral_congr fun t _ => hgeom t
    · exact ((continuous_const.add (continuous_pow 2)).inv₀ hden_ne).intervalIntegrable 0 x
    · exact (by fun_prop : Continuous fun t : ℝ =>
        ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * t ^ (2 * j)).intervalIntegrable 0 x
  have hlo : 0 < Real.arctan x - arctanPartial x n := by
    rw [hdiff]
    exact integral_pow_div_one_add_sq_pos n hx0
  have hhi_int : x ^ (2 * n + 1) / (2 * n + 1) = ∫ t in (0 : ℝ)..x, t ^ (2 * n) := by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    norm_cast
  have hgap : (x ^ (2 * n + 1) / (2 * n + 1)) - (Real.arctan x - arctanPartial x n) =
      ∫ t in (0 : ℝ)..x, t ^ (2 * (n + 1)) / (1 + t ^ 2) := by
    rw [hhi_int, hdiff, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      have hden : 1 + t ^ 2 ≠ 0 := hden_ne t
      field_simp [hden]
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      ring
    · exact (continuous_pow (2 * n)).intervalIntegrable 0 x
    · exact ((continuous_pow (2 * n)).div (continuous_const.add (continuous_pow 2))
        hden_ne).intervalIntegrable 0 x
  have hhi : 0 < (x ^ (2 * n + 1) / (2 * n + 1)) - (Real.arctan x - arctanPartial x n) := by
    rw [hgap]
    exact integral_pow_div_one_add_sq_pos (n + 1) hx0
  exact ⟨by linarith, by linarith⟩

private def arctanPartialQ (x : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, (-1 : ℚ) ^ j * x ^ (2 * j + 1) / (2 * j + 1)

private theorem arctanPartialQ_cast (x : ℚ) (n : ℕ) :
    (arctanPartialQ x n : ℝ) = arctanPartial (x : ℝ) n := by
  unfold arctanPartialQ arctanPartial
  push_cast
  rfl

private theorem machin_pi_lo_pos_Q :
    (0 : ℚ) < 16 * arctanPartialQ (1 / 5) 16 -
      4 * (arctanPartialQ (1 / 239) 6 + (1 / 239 : ℚ) ^ 13 / 13) := by
  decide +kernel

private theorem machin_c_hi_Q :
    3 / (4 * (16 * arctanPartialQ (1 / 5) 16 -
      4 * (arctanPartialQ (1 / 239) 6 + (1 / 239 : ℚ) ^ 13 / 13))) <
      (620350490899400017 / 10 ^ 18 : ℚ) ^ 3 := by
  decide +kernel

/-- Certified upper bound `c = (3 / (4 π))^(1/3) < 620350490899400017 / 10 ^ 18`. -/
theorem c_lt_cplus : c < 620350490899400017 / 10 ^ 18 := by
  have hbrA := arctan_brackets (x := 1 / 5) (by norm_num) (n := 16) (by decide)
  have hbrB := arctan_brackets (x := 1 / 239) (by norm_num) (n := 6) (by decide)
  set pi_lo : ℝ := 16 * arctanPartial (1 / 5) 16 -
    4 * (arctanPartial (1 / 239) 6 + (1 / 239 : ℝ) ^ 13 / 13)
  have hpi_lo_pos : 0 < pi_lo := by
    have hq : ((0 : ℚ) : ℝ) <
        ((16 * arctanPartialQ (1 / 5) 16 -
          4 * (arctanPartialQ (1 / 239) 6 + (1 / 239 : ℚ) ^ 13 / 13) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr machin_pi_lo_pos_Q
    push_cast [arctanPartialQ_cast] at hq
    exact hq
  have hpi_lo : pi_lo < Real.pi := by
    dsimp [pi_lo]
    rw [machin_identity]
    linarith [hbrA.1, hbrB.2]
  have hc_hi_cube : 3 / (4 * pi_lo) < (620350490899400017 / 10 ^ 18 : ℝ) ^ 3 := by
    have hq := Rat.cast_lt (K := ℝ).mpr machin_c_hi_Q
    push_cast [arctanPartialQ_cast] at hq
    exact hq
  have hlt : 3 / (4 * Real.pi) < (620350490899400017 / 10 ^ 18 : ℝ) ^ 3 := by
    have h1 : 3 / (4 * Real.pi) < 3 / (4 * pi_lo) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    exact h1.trans hc_hi_cube
  unfold c
  exact rpow_third_lt_of_lt_cube (by positivity) (by norm_num) hlt

end

end LiebOxford.Blueprint.T2.A
