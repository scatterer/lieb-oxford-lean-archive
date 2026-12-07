import LO_C0_Statement
import LO_C0_BaseHelpers
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Consolidated module `LO_C0_W_Coulomb`

Combines: `LO_C0_W_Coulomb`, `LO_C0_W_Transfer`, `LO_C0_W_Dilation`.
-/

section LO_C0_W_Coulomb_sec

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided

namespace LiebOxford.Blueprint.C0.W
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw phys)

def weight : Units → ℝ
  | .phys => 1
  | .raw => c ^ 3

theorem weight_pos (k : Units) : 0 < weight k := by
  cases k with
  | phys => exact zero_lt_one
  | raw => exact pow_pos c_pos _

theorem dx_eq (k : Units) (f : R3 → ℝ) : k.dxDensity f = fun y => weight k * f y := by
  cases k <;> simp [Units.dxDensity, weight]

private theorem space_eq (k : Units) : k.space = ENNReal.ofReal (weight k) • volume := by
  cases k <;> simp [Units.space, weight]

theorem chart_integrable (k : Units) {E : Type*} [NormedAddCommGroup E] {f : R3 → E} :
    Integrable f k.space ↔ Integrable f volume := by
  rw [space_eq, integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (weight_pos k)) ENNReal.ofReal_ne_top]

theorem chart_ae (k : Units) {p : R3 → Prop} :
    (∀ᵐ x ∂k.space, p x) ↔ ∀ᵐ x ∂volume, p x := by
  rw [space_eq, ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (weight_pos k))]

theorem chart_integral (k : Units) (f : R3 → ℝ) :
    (∫ x, f x ∂k.space) = weight k * ∫ x, f x := by
  rw [space_eq, integral_smul_measure, ENNReal.toReal_ofReal (weight_pos k).le, smul_eq_mul]

theorem pot_integral (k : Units) (g : R3 → ℝ) (x : R3) :
    k.pot g x = ∫ y, g y * ‖x-y‖⁻¹ ∂k.space := by
  rw [Units.pot, coulombPot, dx_eq, chart_integral, ← integral_const_mul]
  simp only [mul_assoc]

theorem energy_integral (k : Units) (g : R3 → ℝ) :
    k.energy g = (1/2) * ∫ x, g x * k.pot g x ∂k.space := by
  calc
    _ = (1/2) * ∫ x, k.dxDensity g x * k.pot g x := by
      unfold Units.energy DirectCoulomb Units.pot coulombPot
      simp only [mul_assoc, integral_const_mul]
    _ = _ := by rw [chart_integral, dx_eq]; simp only [mul_assoc, integral_const_mul]

theorem abs_integral_mul_le {μ : Measure R3} {f v : R3 → ℝ} (hf : Integrable f μ) {D : ℝ}
    (hv : ∀ x, |v x| ≤ D) :
    |∫ x, f x * v x ∂μ| ≤ D * oneNorm μ f := by
  rw [oneNorm, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun x => abs_nonneg (f x * v x)) (hf.abs.const_mul D) ?_)
  exact ae_of_all _ fun x => by
    change |f x * v x| ≤ D * |f x|
    rw [abs_mul, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hv x) (abs_nonneg _)

private theorem capped_abs {g : R3 → ℝ} (hg : Integrable g volume) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ᵐ y ∂volume, |g y| ≤ B) :
    ∃ a : R3 → ℝ, AdmissibleBg a ∧ (∀ y, a y ≤ B) ∧ (fun y => |g y|) =ᵐ[volume] a := by
  let a := fun y => min |g y| B
  have heq : (fun y => |g y|) =ᵐ[volume] a := hb.mono fun _ hy => (min_eq_left hy).symm
  exact ⟨a, ⟨fun _ => le_min (abs_nonneg _) hB, hg.abs.congr heq, B, fun _ => min_le_right _ _⟩,
    fun _ => min_le_right _ _, heq⟩

private theorem finite_dx {g : R3 → ℝ} (hg : Integrable g volume) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ᵐ y ∂volume, |g y| ≤ B) :
    CoulombIntegrable g ∧ ∀ x, Integrable (fun y => g y * ‖x-y‖⁻¹) volume := by
  obtain ⟨a, ha, _, heq⟩ := capped_abs hg hB hb
  have hm := hg.aestronglyMeasurable.aemeasurable
  constructor
  · refine ⟨hg, ha.coulombIntegrable.2.mono' ?_ ?_⟩
    · exact ((hm.comp_fst.mul hm.comp_snd).mul
        (by fun_prop : Measurable fun p : R3 × R3 => ‖p.1 - p.2‖⁻¹).aemeasurable).aestronglyMeasurable
    · filter_upwards [quasiMeasurePreserving_fst.ae heq, quasiMeasurePreserving_snd.ae heq] with p h1 h2
      simp only [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _)]
      exact le_of_eq (by rw [show |g p.1| = a p.1 from h1, show |g p.2| = a p.2 from h2])
  · intro x
    refine (integrable_inv_norm_mul_of_admissibleBg ha x).mono'
      ((hm.mul (by fun_prop : Measurable fun y : R3 => ‖x-y‖⁻¹).aemeasurable).aestronglyMeasurable) ?_
    filter_upwards [heq] with y hy
    simp only [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _), hy, le_refl]

theorem coulombFinite_of_cap (k : Units) {g : R3 → ℝ} (hg : Integrable g k.space) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ᵐ y ∂k.space, |g y| ≤ B) : CoulombFinite k g := by
  have hd := finite_dx ((chart_integrable k).1 hg) hB ((chart_ae k).1 hb)
  have hci := hd.1.const_mul (weight k)
  rw [CoulombFinite, dx_eq]
  refine ⟨hci, fun x => ?_, hci.2.integral_prod_left, fun x => (chart_integrable k).2 (hd.2 x), ?_⟩
  · simpa only [mul_assoc] using ((hd.2 x).const_mul (weight k)).const_mul (weight k * g x)
  · rw [space_eq, Measure.prod_smul_left, Measure.prod_smul_right]
    exact (hd.1.2.smul_measure ENNReal.ofReal_ne_top).smul_measure ENNReal.ofReal_ne_top

private def near : Units → ℝ
  | .phys => 2 * Real.pi
  | .raw => 3 / 2

private theorem split_bound (k : Units) {g : R3 → ℝ} (hg : Integrable g k.space) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ᵐ y ∂k.space, |g y| ≤ B) (x : R3) {r : ℝ} (hr : 0 < r) :
    k.pot (fun y => |g y|) x ≤ near k * B * r^2 + oneNorm k.space g / r := by
  obtain ⟨a, ha, hcap, heq⟩ := capped_abs ((chart_integrable k).1 hg) hB ((chart_ae k).1 hb)
  have hnear : weight k * (2 * Real.pi) = near k := by
    cases k with
    | phys => simp [weight, near]
    | raw => rw [weight, near, c_cubed]; field_simp [Real.pi_ne_zero]; norm_num
  have h := S.coulombPot_le_cap_mass ha hcap (inv_pos.mpr hr) x
  have hle := mul_le_mul_of_nonneg_left h (weight_pos k).le
  rw [pot_integral, chart_integral, oneNorm, chart_integral]
  rw [show (∫ y, |g y| * ‖x-y‖⁻¹) = coulombPot a x from coulombPot_congr_ae heq x,
    integral_congr_ae heq, ← hnear]
  convert hle using 1
  field_simp [hr.ne']

private theorem pot_abs (k : Units) (g : R3 → ℝ) (x : R3) :
    |k.pot g x| ≤ k.pot (fun y => |g y|) x := by
  simp only [pot_integral]
  refine abs_integral_le_integral_abs.trans_eq ?_
  simp only [abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _)]

private theorem optimized_bound (k : Units) {g : R3 → ℝ} (hg : Integrable g k.space) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ᵐ y ∂k.space, |g y| ≤ B) (x : R3) :
    k.pot (fun y => |g y|) x ≤ (near k + 1) * B ^ (1/3 : ℝ) * (oneNorm k.space g) ^ (2/3 : ℝ) := by
  let L := oneNorm k.space g
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have hzero (heq : (fun y => |g y|) =ᵐ[k.space] 0) : k.pot (fun y => |g y|) x = 0 := by
    rw [pot_integral]
    apply integral_eq_zero_of_ae
    filter_upwards [heq] with y hy
    simp [show |g y| = 0 from hy]
  rcases eq_or_lt_of_le hB with h | h
  · subst B
    rw [hzero (hb.mono fun y hy => le_antisymm hy (abs_nonneg _))]
    norm_num
  rcases eq_or_lt_of_le hL with hz | hz
  · have heq := (integral_eq_zero_iff_of_nonneg (fun y => abs_nonneg (g y)) hg.abs).1 hz.symm
    change _ ≤ _ * L ^ (2 / 3 : ℝ)
    rw [hzero heq, ← hz]
    norm_num
  let b := B ^ (1/3 : ℝ)
  let l := L ^ (1/3 : ℝ)
  have hbpos : 0 < b := Real.rpow_pos_of_pos h _
  have hlpos : 0 < l := Real.rpow_pos_of_pos hz _
  have bc : b^3 = B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]; norm_num
  have lc : l^3 = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num
  have ls : l^2 = L^(2/3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num
  change _ ≤ (near k + 1) * b * L ^ (2/3 : ℝ)
  refine (split_bound k hg hB hb x (div_pos hlpos hbpos)).trans_eq ?_
  change near k * B * (l/b)^2 + L / (l/b) = _
  rw [← ls, ← bc, ← lc]
  field_simp [hbpos.ne', hlpos.ne']

private theorem energy_sub (k : Units) {g j : R3 → ℝ}
    (hg : CoulombIntegrable (k.dxDensity g)) (hj : CoulombIntegrable (k.dxDensity j)) :
    k.energy g - k.energy j = (1/2) * ∫ x, (g-j) x * k.pot (g+j) x ∂k.space := by
  let f := k.dxDensity g
  let t := k.dxDensity j
  have hsub : k.dxDensity (g-j) = f-t := by
    ext x; simp only [f, t, dx_eq, Pi.sub_apply, mul_sub]
  have hadd : k.dxDensity (g+j) = f+t := by
    ext x; simp only [f, t, dx_eq, Pi.add_apply, mul_add]
  have hi := two_mul_DirectCoulombBilinear_eq_integral_mul_coulombPot (hg.sub hj) (hg.add hj)
  have hpol : DirectCoulombBilinear (f-t) (f+t) = k.energy g - k.energy j := by
    change DirectCoulombBilinear (fun x => f x - t x) (f+t) = DirectCoulomb f - DirectCoulomb t
    rw [DirectCoulombBilinear_sub_left_loc hg hj (hg.add hj)]
    change DirectCoulombBilinear f (fun x => f x + t x) - DirectCoulombBilinear t (fun x => f x + t x) = _
    rw [DirectCoulombBilinear_add_right_loc hg hg hj, DirectCoulombBilinear_add_right_loc hj hg hj,
      DirectCoulomb_eq_bilinear hg, DirectCoulomb_eq_bilinear hj, DirectCoulombBilinear_symm hj hg]
    ring
  rw [← hpol, chart_integral, ← integral_const_mul, Units.pot, hadd]
  change 2 * DirectCoulombBilinear (f-t) (f+t) = ∫ x, (f-t) x * coulombPot (f+t) x at hi
  have hcoef (x : R3) : (f-t) x = weight k * (g-j) x := by rw [← hsub, dx_eq]
  simp_rw [hcoef] at hi
  simp only [mul_assoc] at hi
  linarith only [hi]

theorem l2 : L2Statement := by
  intro k
  constructor
  · intro g B hg hB hb
    have hfin := coulombFinite_of_cap k hg hB hb
    have hafin := coulombFinite_of_cap k hg.abs hB (by simpa only [abs_abs] using hb :
      ∀ᵐ y ∂k.space, abs (abs (g y)) ≤ B)
    refine ⟨hfin, hafin, fun x _ hr => split_bound k hg hB hb x hr, optimized_bound k hg hB hb, ?_⟩
    change |k.energy g| ≤ (near k + 1) / 2 * B ^ (1/3 : ℝ) * (oneNorm k.space g) ^ (5/3 : ℝ)
    let L := oneNorm k.space g
    have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
    have hbnd := abs_integral_mul_le hg (fun x => (pot_abs k g x).trans (optimized_bound k hg hB hb x))
    rw [energy_integral, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    change _ ≤ (near k + 1) / 2 * B ^ (1/3 : ℝ) * L ^ (5/3 : ℝ)
    rw [show (5/3 : ℝ) = 2/3 + 1 by norm_num, Real.rpow_add_one' hL (by norm_num)]
    linarith only [hbnd]
  · intro g j B hg hj ⟨D, hD⟩ ⟨E, hE⟩ hB hb
    have hgc := (coulombFinite_of_cap k hg (abs_nonneg D) (hD.mono fun _ h => h.trans (le_abs_self D))).1
    have hjc := (coulombFinite_of_cap k hj (abs_nonneg E) (hE.mono fun _ h => h.trans (le_abs_self E))).1
    have hh (x : R3) : |k.pot (g+j) x| ≤ near k * B + oneNorm k.space (g+j) := by
      refine (pot_abs k (g+j) x).trans ?_
      simpa only [one_pow, mul_one, div_one] using split_bound k (hg.add hj) hB hb x zero_lt_one
    change _ ≤ (1/2) * oneNorm k.space (g-j) * (near k * B + oneNorm k.space (g+j))
    rw [energy_sub k hgc hjc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    linarith only [abs_integral_mul_le (hg.sub hj) hh]

end
end LiebOxford.Blueprint.C0.W

end LO_C0_W_Coulomb_sec

section LO_C0_W_Dilation_sec

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace LiebOxford.Blueprint.C0.W
noncomputable section
open _root_.LiebOxford.Blueprint.C0.Units (raw phys)
local notation "ν" => raw.space

def stretch : R3 ≃ᵐ R3 where
  toFun y := c • y
  invFun x := c⁻¹ • x
  left_inv y := by dsimp only; rw [smul_smul, inv_mul_cancel₀ c_pos.ne', one_smul]
  right_inv x := by dsimp only; rw [smul_smul, mul_inv_cancel₀ c_pos.ne', one_smul]
  measurable_toFun := by change Measurable (fun y : R3 => c • y); fun_prop
  measurable_invFun := by change Measurable (fun x : R3 => c⁻¹ • x); fun_prop

theorem stretch_preserving : MeasurePreserving stretch ν volume := by
  refine ⟨stretch.measurable, ?_⟩
  change (ENNReal.ofReal (c^3) • (volume : Measure R3)).map (fun x => c • x) = volume
  rw [Measure.map_smul, map_addHaar_smul volume c_pos.ne', finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos c_pos 3)), smul_smul, ← ENNReal.ofReal_mul (pow_nonneg c_pos.le 3),
    mul_inv_cancel₀ (pow_ne_zero _ c_pos.ne'), ENNReal.ofReal_one, one_smul]
  exact stretch.measurable.aemeasurable

theorem integral_stretch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : R3 → E) :
    (∫ x, f (c • x) ∂ν) = ∫ y, f y := stretch_preserving.integral_comp' f

theorem integrable_stretch {E : Type*} [NormedAddCommGroup E] {f : R3 → E} :
    Integrable (fun y => f (c • y)) ν ↔ Integrable f volume :=
  stretch_preserving.integrable_comp_emb stretch.measurableEmbedding

end
end LiebOxford.Blueprint.C0.W

end LO_C0_W_Dilation_sec
