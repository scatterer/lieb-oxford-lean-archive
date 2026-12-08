import LO_T2O_GEO_Common

/-! Lemma S11 of the Supplemental Material: integrate the multiplicity of the midpoint balls and reverse the roles
of the observation and overlap points. -/

open MeasureTheory Set
open scoped Classical ENNReal
open LiebOxford (R3)
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.T2

namespace LiebOxford.Blueprint.T2O.GEO

noncomputable section

local notation "ν" => Units.raw.space

private theorem sqrt_two_a_add_ell_le : Real.sqrt 2 * oA + oEll ≤ 3 / 2 := by
  have hs : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  norm_num [oA, oEll]
  linarith only [hs]

private theorem a_add_ell_le : oA + oEll ≤ 1 - oBeta := by
  norm_num [oA, oEll, oBeta]

private theorem midpoint_left_norm (a b : R3) :
    ‖a - (1 / 2 : ℝ) • (a + b)‖ = ‖a - b‖ / 2 := by
  rw [show a - (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (a - b) by module,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

private theorem midpoint_norm_from (a b y : R3) :
    ‖(1 / 2 : ℝ) • (a + b) - y‖ ≤ (‖a - y‖ + ‖b - y‖) / 2 := by
  rw [show (1 / 2 : ℝ) • (a + b) - y = (1 / 2 : ℝ) • ((a - y) + (b - y)) by module,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)

private theorem blichfeldtWeight_le_one (R : ℝ) (v : R3) : blichfeldtWeight R v ≤ 1 := by
  unfold blichfeldtWeight
  split_ifs
  · exact max_le (sub_le_self _ (by positivity)) zero_le_one
  · exact zero_le_one

private theorem blichfeldtWeight_zero {R : ℝ} {v : R3} (hR : 0 < R) (hv : R ≤ ‖v‖) :
    blichfeldtWeight R v = 0 := by
  rw [blichfeldtWeight, ite_eq_left hR, max_eq_right]
  exact sub_nonpos.mpr
    ((one_le_div (sq_pos_of_pos hR)).mpr (pow_le_pow_left₀ hR.le hv 2))

private theorem occCount_measurable {N : ℕ} {r : R3 → ℝ} (hr : Continuous r) (X : Config N) :
    Measurable (occCount r X) := by
  have heq : occCount r X = fun z => ∑ i : Fin N,
      if ‖X i - z‖ < r z then (1 : ℝ) else 0 := by
    funext z
    simp [occCount, Finset.sum_boole]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_lt (continuous_const.sub continuous_id).norm.measurable hr.measurable)
    measurable_const measurable_const

private theorem midpoint_multiplicity {N : ℕ} {r : R3 → ℝ} (X : Config N)
    {B : Set R3} {I U : Finset (Fin N)} {p : Fin N → Fin N} {s : ℝ}
    (c : Fin N → R3) (hdisj : Disjoint I U) (hp : ∀ i ∈ U, p i ∈ I)
    (hball : ∀ i ∈ U, Metric.ball (c i) s ⊆ B)
    (hocc : ∀ i ∈ U, ∀ z ∈ Metric.ball (c i) s, ‖X i - z‖ < r z ∧ ‖X (p i) - z‖ < r z)
    (z : R3) :
    (∑ i ∈ U, (Metric.ball (c i) s).indicator (fun _ => (1 : ℝ≥0∞)) z) ≤
      B.indicator (fun z => ENNReal.ofReal (max (occCount r X z - 1) 0)) z := by
  let T := U.filter fun i => z ∈ Metric.ball (c i) s
  have hsum : (∑ i ∈ U, (Metric.ball (c i) s).indicator (fun _ => (1 : ℝ≥0∞)) z) =
      (T.card : ℝ≥0∞) := by
    simp [Set.indicator, T, Finset.sum_boole]
  rw [hsum]
  by_cases hT : T.Nonempty
  · obtain ⟨i, hi⟩ := hT
    obtain ⟨hiU, hiz⟩ := Finset.mem_filter.mp hi
    let A := Finset.univ.filter (fun j : Fin N => ‖X j - z‖ < r z)
    have hpT : p i ∉ T := by
      intro hm
      exact Finset.disjoint_left.mp hdisj (hp i hiU) (Finset.mem_filter.mp hm).1
    have hsub : insert (p i) T ⊆ A := by
      intro j hj
      rw [Finset.mem_insert] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hj with rfl | hj
      · exact (hocc i hiU z hiz).2
      · obtain ⟨hjU, hjz⟩ := Finset.mem_filter.mp hj
        exact (hocc j hjU z hjz).1
    have hcard : T.card + 1 ≤ A.card := by
      simpa only [Finset.card_insert_of_notMem hpT] using Finset.card_le_card hsub
    have hreal : (T.card : ℝ) + 1 ≤ occCount r X z := by
      change (T.card : ℝ) + 1 ≤ (A.card : ℝ)
      exact_mod_cast hcard
    rw [indicator_of_mem (hball i hiU hiz), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal
      ((le_sub_iff_add_le.mpr hreal).trans (le_max_left _ _))
  · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    rw [he, Finset.card_empty, Nat.cast_zero]
    exact zero_le

private theorem packing_point {N : ℕ} {r : R3 → ℝ} (hp : ∀ y, 0 < r y)
    (X : Config N) {y : R3} (hy : y ∈ packSet r) :
    ENNReal.ofReal ((r y)⁻¹ ^ 4 * packMass r X y) ≤ ENNReal.ofReal ((r y)⁻¹ ^ 4) +
      ENNReal.ofReal ((r y)⁻¹ ^ 7 / oEll ^ 3) *
        ∫⁻ z in Metric.ball y ((3 / 2) * r y), ENNReal.ofReal (max (occCount r X z - 1) 0) ∂ν := by
  let R := r y
  let S := Finset.univ.filter (fun i : Fin N => ‖X i - y‖ < Real.sqrt 2 * oA * R)
  let I := greedyKeep X S (oA * R)
  let U := S \ I
  let w := fun i : Fin N => packWeight r y (X i)
  have hR : 0 < R := hp y
  have hscale : 0 < Real.sqrt 2 * oA * R := mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) oA_pos) hR
  obtain ⟨hIS, _, hhub, hsum⟩ := LiebOxford.Blueprint.T2O.Helpers.greedyKeep_comb X S (mul_pos oA_pos hR)
  have hcut : packMass r X y = ∑ i ∈ S, w i := by
    change (∑ i : Fin N, w i) = _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin N => ‖X i - y‖ < Real.sqrt 2 * oA * R)]
    have hz : (∑ i ∈ Finset.univ.filter
        (fun i : Fin N => ¬ ‖X i - y‖ < Real.sqrt 2 * oA * R), w i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := not_lt.mp (Finset.mem_filter.mp hi).2
      exact blichfeldtWeight_zero hscale (by rwa [norm_sub_rev])
    rw [hz, add_zero]
  have hkeep : (∑ i ∈ I, w i) ≤ 1 := by
    simpa only [w, packWeight, ← mul_assoc] using hsum y
  have hone : packMass r X y ≤ 1 + (U.card : ℝ) := by
    rw [hcut, ← Finset.sum_sdiff hIS (f := w), add_comm]
    have hU : (∑ i ∈ U, w i) ≤ (U.card : ℝ) := by
      calc
        _ ≤ ∑ _i ∈ U, (1 : ℝ) := Finset.sum_le_sum fun _ _ => blichfeldtWeight_le_one _ _
        _ = _ := by simp
    exact add_le_add hkeep hU
  have hp' (i : Fin N) (hi : i ∈ U) : ∃ j ∈ I, j < i ∧ ‖X i - X j‖ < 2 * (oA * R) :=
    hhub i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  let p := fun i : Fin N => if h : i ∈ U then (hp' i h).choose else i
  have hpI (i : Fin N) (hi : i ∈ U) : p i ∈ I := by
    simpa only [p, dite_eq_left hi] using (hp' i hi).choose_spec.1
  have hpdist (i : Fin N) (hi : i ∈ U) : ‖X i - X (p i)‖ < 2 * (oA * R) := by
    simpa only [p, dite_eq_left hi] using (hp' i hi).choose_spec.2.2
  let c := fun i : Fin N => (1 / 2 : ℝ) • (X i + X (p i))
  let s := oEll * R
  let B := Metric.ball y ((3 / 2) * R)
  have hs : 0 < s := mul_pos oEll_pos hR
  have hball (i : Fin N) (hi : i ∈ U) : Metric.ball (c i) s ⊆ B := by
    intro z hz
    have hz' : ‖z - c i‖ < s := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hi' : ‖X i - y‖ < Real.sqrt 2 * oA * R :=
      (Finset.mem_filter.mp ((Finset.mem_sdiff.mp hi).1 : i ∈ S)).2
    have hj' : ‖X (p i) - y‖ < Real.sqrt 2 * oA * R :=
      (Finset.mem_filter.mp (hIS (hpI i hi))).2
    have hmid : ‖c i - y‖ ≤ Real.sqrt 2 * oA * R :=
      (midpoint_norm_from _ _ _).trans (by linarith only [hi', hj'])
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖z - y‖ ≤ ‖z - c i‖ + ‖c i - y‖ := norm_sub_le_norm_sub_add_norm_sub z (c i) y
      _ < s + Real.sqrt 2 * oA * R := add_lt_add_of_lt_of_le hz' hmid
      _ ≤ (3 / 2) * R := by
        convert mul_le_mul_of_nonneg_right sqrt_two_a_add_ell_le hR.le using 1
        dsimp [s]
        ring
  have hpairs (i : Fin N) (hi : i ∈ U) (z : R3) (hz : z ∈ Metric.ball (c i) s) :
      ‖X i - z‖ < r z ∧ ‖X (p i) - z‖ < r z := by
    have hz' : ‖c i - z‖ < s := by
      simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev (c i) z] using hz
    have hzB : ‖z - y‖ < (3 / 2) * R := by
      simpa only [B, Metric.mem_ball, dist_eq_norm] using hball i hi hz
    have hrz := (stable_bounds hy hR hzB.le).1
    have hmidl : ‖X i - c i‖ ≤ oA * R := by
      rw [midpoint_left_norm]
      linarith only [hpdist i hi]
    have hmidr : ‖X (p i) - c i‖ ≤ oA * R := by
      have hc : c i = (1 / 2 : ℝ) • (X (p i) + X i) := by simp only [c, add_comm]
      rw [hc, midpoint_left_norm, norm_sub_rev]
      linarith only [hpdist i hi]
    have hsum' : oA * R + s ≤ r z := by
      refine le_trans ?_ hrz
      simpa only [s, add_mul] using mul_le_mul_of_nonneg_right a_add_ell_le hR.le
    exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ (c i) _).trans_lt
      ((add_lt_add_of_le_of_lt hmidl hz').trans_le hsum'),
      (norm_sub_le_norm_sub_add_norm_sub _ (c i) _).trans_lt
        ((add_lt_add_of_le_of_lt hmidr hz').trans_le hsum')⟩
  have hdisj : Disjoint I U := Finset.disjoint_left.mpr
    fun _ hi hu => (Finset.mem_sdiff.mp hu).2 hi
  have hcount : ENNReal.ofReal (s ^ 3) * (U.card : ℝ≥0∞) ≤
      ∫⁻ z in B, ENNReal.ofReal (max (occCount r X z - 1) 0) ∂ν := by
    have hle := lintegral_mono (μ := ν) (midpoint_multiplicity X c hdisj hpI hball hpairs)
    rw [lintegral_indicator measurableSet_ball,
      lintegral_finsetSum _ (fun _ _ => measurable_const.indicator measurableSet_ball)] at hle
    have hball_vol (i : Fin N) :
        (∫⁻ z, (Metric.ball (c i) s).indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν) =
          ENNReal.ofReal (s ^ 3) := by
      rw [lintegral_indicator measurableSet_ball, setLIntegral_const, one_mul, LiebOxford.Blueprint.T2O.Helpers.nu_ball_eq hs.le]
    simp only [hball_vol, Finset.sum_const, nsmul_eq_mul] at hle
    rwa [mul_comm (U.card : ℝ≥0∞)] at hle
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hone (by positivity))).trans ?_
  rw [mul_add, mul_one, ENNReal.ofReal_add (by positivity) (by positivity)]
  have hq : 0 ≤ R⁻¹ ^ 7 / oEll ^ 3 := by have := oEll_pos; positivity
  have hfac : (r y)⁻¹ ^ 4 = (R⁻¹ ^ 7 / oEll ^ 3) * s ^ 3 := by
    dsimp [s, R]
    field_simp [(hp y).ne', oEll_pos.ne']
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (r y)⁻¹ ^ 4), ENNReal.ofReal_natCast, hfac,
    ENNReal.ofReal_mul hq, mul_assoc]
  exact add_le_add_right (mul_le_mul_right hcount _) _

theorem packing_proof : T2OPackingStatement := by
  intro r hr hp N X
  let d : ℝ := 3 / 2
  let lo := 1 - oBeta
  let hi := 1 + oBeta
  let G := radiusRegion r d lo hi
  let A : R3 → ℝ≥0∞ := fun y => ENNReal.ofReal ((r y)⁻¹ ^ 4)
  let f : R3 → ℝ≥0∞ := fun z => ENNReal.ofReal ((r z)⁻¹ ^ 4 * max (occCount r X z - 1) 0)
  let c : ℝ := hi ^ 4 / oEll ^ 3
  have hd : 0 < d := by norm_num [d]
  have hlo : 0 < lo := one_sub_oBeta_pos
  have hhi : 0 < hi := one_add_oBeta_pos
  have hc : 0 ≤ c := div_nonneg (pow_nonneg hhi.le _) (pow_nonneg oEll_pos.le _)
  have hA : Measurable A := (hr.measurable.inv.pow_const 4).ennreal_ofReal
  have hf : Measurable f :=
    ((hr.measurable.inv.pow_const 4).mul
      (((occCount_measurable hr X).sub_const 1).max measurable_const)).ennreal_ofReal
  have hH := (isClosed_packSet hr hp).measurableSet
  have hloc (y : R3) (hy : y ∈ packSet r) :
      ENNReal.ofReal ((r y)⁻¹ ^ 4 * packMass r X y) ≤ A y +
        ENNReal.ofReal c * (ENNReal.ofReal ((r y)⁻¹ ^ 3) * ∫⁻ z in G y, f z ∂ν) := by
    have heq : Metric.ball y (d * r y) = G y := by
      ext z
      rw [Metric.mem_ball, dist_eq_norm]
      constructor
      · intro hz
        exact ⟨hz, stable_bounds hy (hp y) hz.le⟩
      · intro hz
        exact hz.1
    refine (packing_point hp X hy).trans ?_
    rw [heq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply add_le_add_right
    refine setLIntegral_mono' (measurableSet_radiusRegion hr d lo hi y) fun z hz => ?_
    let b := max (occCount r X z - 1) 0
    have hb : 0 ≤ b := le_max_right _ _
    have hfac : (r y)⁻¹ ^ 7 / oEll ^ 3 ≤ c * ((r y)⁻¹ ^ 3 * (r z)⁻¹ ^ 4) := by
      have h := inv_pow_le_scaled (hp y) (hp z) hz.2.2 4
      have hm := mul_le_mul_of_nonneg_left h
        (div_nonneg (pow_nonneg (inv_nonneg.mpr (hp y).le) 3) (pow_nonneg oEll_pos.le 3))
      change _ ≤ (hi ^ 4 / oEll ^ 3) * _
      convert hm using 1 <;> ring
    have hq : 0 ≤ (r y)⁻¹ ^ 7 / oEll ^ 3 :=
      div_nonneg (pow_nonneg (inv_nonneg.mpr (hp y).le) _) (pow_nonneg oEll_pos.le _)
    dsimp only [f]
    rw [← ENNReal.ofReal_mul hq,
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (hp y).le) 3), ← ENNReal.ofReal_mul hc]
    apply ENNReal.ofReal_le_ofReal
    change ((r y)⁻¹ ^ 7 / oEll ^ 3) * b ≤ c * ((r y)⁻¹ ^ 3 * ((r z)⁻¹ ^ 4 * b))
    exact (mul_le_mul_of_nonneg_right hfac hb).trans_eq (by ring)
  calc
    _ ≤ ∫⁻ y in packSet r, A y +
        ENNReal.ofReal c * (ENNReal.ofReal ((r y)⁻¹ ^ 3) * ∫⁻ z in G y, f z ∂ν) ∂ν :=
      setLIntegral_mono' hH hloc
    _ = (∫⁻ y in packSet r, A y ∂ν) + ENNReal.ofReal c *
          (∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 3) * ∫⁻ z in G y, f z ∂ν ∂ν) := by
      rw [lintegral_add_left hA, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (∫⁻ y in packSet r, A y ∂ν) + ENNReal.ofReal c *
          (ENNReal.ofReal ((d * hi / lo) ^ 3) * ∫⁻ z, f z ∂ν) := by
      exact add_le_add_right (mul_le_mul_right (radiusRegion_integral_le hr hp hd hlo hhi _ hf) _) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc]
      congr 3
      unfold oPackConst
      dsimp [c, d, lo, hi]
      field_simp [oEll_pos.ne', one_sub_oBeta_pos.ne']

end

end LiebOxford.Blueprint.T2O.GEO
