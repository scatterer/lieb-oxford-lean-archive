import LO_T2O_Statement
import LO_T2O_Helpers

/-! Shared geometry and the radius-weighted Tonelli estimate for Lemmas S11 and S13 of the Supplemental Material. -/

open MeasureTheory Set
open scoped Classical ENNReal
open LiebOxford (R3)
open LiebOxford.Blueprint.C0

namespace LiebOxford.Blueprint.T2O.GEO

noncomputable section

local notation "ν" => Units.raw.space

theorem oEps_pos : 0 < oEps := by norm_num [oEps]
theorem oA_pos : 0 < oA := by norm_num [oA]
theorem oEll_pos : 0 < oEll := by norm_num [oEll]
theorem one_sub_oEps_pos : 0 < 1 - oEps := by norm_num [oEps]
theorem one_add_oEps_pos : 0 < 1 + oEps := by norm_num [oEps]
theorem one_sub_oBeta_pos : 0 < 1 - oBeta := by norm_num [oBeta]
theorem one_add_oBeta_pos : 0 < 1 + oBeta := by norm_num [oBeta]

theorem stable_bounds {r : R3 → ℝ} {tol d : ℝ} {y z : R3}
    (hy : y ∈ stableSet r tol d) (hry : 0 < r y) (hz : ‖z - y‖ ≤ d * r y) :
    (1 - tol) * r y ≤ r z ∧ r z ≤ (1 + tol) * r y := by
  obtain ⟨hl, hu⟩ := abs_le.mp (hy z hz)
  exact ⟨(le_div_iff₀ hry).mp (by linarith),
    (div_le_iff₀ hry).mp (by linarith)⟩

theorem stable_of_bounds {r : R3 → ℝ} {tol d : ℝ} {y : R3}
    (hry : 0 < r y) (h : ∀ z : R3, ‖z - y‖ ≤ d * r y →
      (1 - tol) * r y ≤ r z ∧ r z ≤ (1 + tol) * r y) :
    y ∈ stableSet r tol d := by
  intro z hz
  obtain ⟨hl, hu⟩ := h z hz
  exact abs_le.mpr ⟨by linarith [(le_div_iff₀ hry).mpr hl],
    by linarith [(div_le_iff₀ hry).mpr hu]⟩

theorem isClosed_stableSet {r : R3 → ℝ} (hr : Continuous r)
    (hp : ∀ y, 0 < r y) (tol d : ℝ) : IsClosed (stableSet r tol d) := by
  let D := {v : R3 | ‖v‖ ≤ d}
  have heq : stableSet r tol d =
      ⋂ v : D, {y | |r (y + r y • v.1) / r y - 1| ≤ tol} := by
    ext y
    rw [mem_iInter]
    constructor
    · intro hy v
      apply hy (y + r y • v.1)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hp y).le, mul_comm d]
      exact mul_le_mul_of_nonneg_left v.2 (hp y).le
    · intro hy z hz
      let v := (r y)⁻¹ • (z - y)
      have hv : v ∈ D := by
        change ‖(r y)⁻¹ • (z - y)‖ ≤ d
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hp y)).le, ← div_eq_inv_mul]
        exact (div_le_iff₀ (hp y)).mpr hz
      have hcoord : y + r y • v = z := by
        dsimp [v]
        rw [smul_smul, mul_inv_cancel₀ (hp y).ne', one_smul]
        abel
      simpa only [mem_ofPred_eq, hcoord] using hy ⟨v, hv⟩
  rw [heq]
  refine isClosed_iInter fun v => isClosed_le ?_ continuous_const
  exact (((hr.comp (continuous_id.add (hr.smul continuous_const))).div hr
    (fun y => (hp y).ne')).sub continuous_const).abs

theorem isClosed_goodSet {r : R3 → ℝ} (hr : Continuous r) (hp : ∀ y, 0 < r y) :
    IsClosed (goodSet r) := isClosed_stableSet hr hp oEps 4

theorem isClosed_packSet {r : R3 → ℝ} (hr : Continuous r) (hp : ∀ y, 0 < r y) :
    IsClosed (packSet r) := isClosed_stableSet hr hp oBeta (3 / 2)

theorem inv_pow_le_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    b⁻¹ ^ n ≤ a⁻¹ ^ n :=
  pow_le_pow_left₀ (inv_nonneg.mpr (ha.le.trans hab)) (inv_anti₀ ha hab) n

theorem inv_pow_le_scaled {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≤ c * a)
    (n : ℕ) : a⁻¹ ^ n ≤ c ^ n * b⁻¹ ^ n := by
  have hbase : a⁻¹ ≤ c * b⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hb, mul_comm, ← div_eq_mul_inv, div_le_iff₀ ha]
    exact h
  rw [← mul_pow]
  exact pow_le_pow_left₀ (inv_pos.mpr ha).le hbase n

/-- The neighbours of a point at a comparable radius. -/
def radiusRegion (r : R3 → ℝ) (d lo hi : ℝ) (y : R3) : Set R3 :=
  {z | ‖z - y‖ < d * r y ∧ lo * r y ≤ r z ∧ r z ≤ hi * r y}

theorem measurableSet_radiusRegion_prod {r : R3 → ℝ} (hr : Continuous r)
    (d lo hi : ℝ) : MeasurableSet {p : R3 × R3 | p.2 ∈ radiusRegion r d lo hi p.1} :=
  (measurableSet_lt (continuous_snd.sub continuous_fst).norm.measurable
      ((hr.comp continuous_fst).const_mul d).measurable).inter
    ((measurableSet_le ((hr.comp continuous_fst).const_mul lo).measurable
        (hr.comp continuous_snd).measurable).inter
      (measurableSet_le (hr.comp continuous_snd).measurable
        ((hr.comp continuous_fst).const_mul hi).measurable))

theorem measurableSet_radiusRegion {r : R3 → ℝ} (hr : Continuous r)
    (d lo hi : ℝ) (y : R3) : MeasurableSet (radiusRegion r d lo hi y) := by
  unfold radiusRegion
  exact (measurableSet_lt (continuous_id.sub continuous_const).norm.measurable
      measurable_const).inter
    ((measurableSet_le measurable_const hr.measurable).inter
      (measurableSet_le hr.measurable measurable_const))

-- Same raw-measure translation calculation as in LO_T2_C_Leakage.
theorem measurePreserving_raw_add_right (a : R3) :
    MeasurePreserving (fun x : R3 => x + a) ν ν := by
  have hvol := measurePreserving_add_right (volume : Measure R3) a
  refine ⟨hvol.measurable, ?_⟩
  rw [Y.raw_space_eq, Measure.map_smul, hvol.map_eq]
  exact hvol.measurable.aemeasurable

/-- Tonelli with the raw volume of the reversed ball. -/
theorem radiusRegion_integral_le {r : R3 → ℝ} (hr : Continuous r) (hp : ∀ y, 0 < r y)
    {d lo hi : ℝ} (hd : 0 < d) (hlo : 0 < lo) (hhi : 0 < hi)
    (S : Set R3) {f : R3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in S, ENNReal.ofReal ((r y)⁻¹ ^ 3) *
      (∫⁻ z in radiusRegion r d lo hi y, f z ∂ν) ∂ν) ≤
      ENNReal.ofReal ((d * hi / lo) ^ 3) * ∫⁻ z, f z ∂ν := by
  let G : Set (R3 × R3) := {p | p.2 ∈ radiusRegion r d lo hi p.1}
  let K : R3 × R3 → ℝ≥0∞ := G.indicator fun p => ENNReal.ofReal ((r p.1)⁻¹ ^ 3) * f p.2
  have hG : MeasurableSet G := measurableSet_radiusRegion_prod hr d lo hi
  have hq : Measurable (fun y => ENNReal.ofReal ((r y)⁻¹ ^ 3)) :=
    (hr.measurable.inv.pow_const 3).ennreal_ofReal
  have hK : Measurable K := ((hq.comp measurable_fst).mul (hf.comp measurable_snd)).indicator hG
  have hrow (y : R3) :
      (∫⁻ z, K (y, z) ∂ν) =
        ENNReal.ofReal ((r y)⁻¹ ^ 3) * (∫⁻ z in radiusRegion r d lo hi y, f z ∂ν) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (measurableSet_radiusRegion hr d lo hi y)]
    refine lintegral_congr fun z => ?_
    dsimp only [K]
    by_cases hz : z ∈ radiusRegion r d lo hi y
    · rw [indicator_of_mem (show (y, z) ∈ G from hz), indicator_of_mem hz]
    · rw [indicator_of_notMem (show (y, z) ∉ G from hz), indicator_of_notMem hz]
  calc
    _ = ∫⁻ y in S, ∫⁻ z, K (y, z) ∂ν ∂ν := by simp_rw [hrow]
    _ ≤ ∫⁻ y, ∫⁻ z, K (y, z) ∂ν ∂ν := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ z, ∫⁻ y, K (y, z) ∂ν ∂ν := lintegral_lintegral_swap hK.aemeasurable
    _ ≤ _ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z => ?_
      let B := Metric.ball z (d * r z / lo)
      have hg (y : R3) :
          K (y, z) ≤ B.indicator
            (fun _ => ENNReal.ofReal (hi ^ 3 * (r z)⁻¹ ^ 3) * f z) y := by
        by_cases h : (y, z) ∈ G
        · have h' : z ∈ radiusRegion r d lo hi y := h
          obtain ⟨hball, hlow, hupp⟩ := h'
          have hyB : y ∈ B := by
            rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
            have hle : r y ≤ r z / lo := (le_div_iff₀ hlo).mpr (by rwa [mul_comm])
            exact hball.trans_le (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hle hd.le)
          dsimp only [K]
          rw [indicator_of_mem h, indicator_of_mem hyB]
          gcongr
          exact inv_pow_le_scaled (hp y) (hp z) hupp 3
        · unfold K
          rw [indicator_of_notMem h]
          exact zero_le
      refine (lintegral_mono hg).trans_eq ?_
      have hB : ν B = ENNReal.ofReal ((d * r z / lo) ^ 3) :=
        LiebOxford.Blueprint.T2O.Helpers.nu_ball_eq (div_nonneg (mul_nonneg hd.le (hp z).le) hlo.le)
      rw [lintegral_indicator measurableSet_ball, setLIntegral_const, hB, mul_right_comm,
        ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hhi.le 3) (pow_nonneg (inv_nonneg.mpr (hp z).le) 3))]
      congr 2
      field_simp [hlo.ne', (hp z).ne']

end

end LiebOxford.Blueprint.T2O.GEO
