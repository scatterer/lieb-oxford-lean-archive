import LO_T2O_Statement

/-!
# Lemma S14: Per-Charge Inequality (`T2OPerChargeStatement`)

Proves `LiebOxford.Blueprint.T2O.LO.perCharge_of : T2OPackingStatement → T2OWeightStatement →
T2OVariationStatement → T2OOccupancyStatement → T2OPerChargeStatement` (Lemma S14 of the
Supplemental Material). Combines the three abstract geometric bounds (cluster GEO) with the occupancy
bound (Lemma S10), the raw marginal identity (`T2.A.l0a`), and the stopping-ball mass identity
`raw.M h y (raw.r h u y) = u` (`C0.X.l4`) via `ℝ≥0∞` Tonelli swaps before converting back to `ℝ`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Gradient BigOperators
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)
open LiebOxford.Blueprint.T2
open LiebOxford.Blueprint.T2O

namespace LiebOxford.Blueprint.T2O.LO

noncomputable section

local notation "ν" => Units.raw.space

/-- The stability set `stableSet r tol rad` is closed (hence measurable) for any continuous
positive radius function `r` and positive scale `rad`. -/
private lemma isClosed_stableSet {r : R3 → ℝ} (hr_cont : Continuous r) (hr_pos : ∀ y, 0 < r y)
    (tol rad : ℝ) (hrad : 0 < rad) : IsClosed (stableSet r tol rad) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  simp only [mem_compl_iff, stableSet, mem_ofPred_eq, not_forall, not_le] at hy
  obtain ⟨z, hz_le, hz_gt⟩ := hy
  let f : ℝ → ℝ := fun t => |r (y + t • (z - y)) / r y - 1|
  have hf_cont : Continuous f :=
    (((hr_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).div_const
      (r y)).sub continuous_const).abs
  have hf1 : tol < f 1 := by
    simpa [f, one_smul, add_sub_cancel] using hz_gt
  have hmem : f ⁻¹' Ioi tol ∈ 𝓝 (1 : ℝ) :=
    hf_cont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hf1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
  set t : ℝ := max (1 / 2 : ℝ) (1 - δ / 2)
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith)
  have ht_ball : t ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : 1 - δ / 2 ≤ t := le_max_right _ _
    exact ⟨by linarith, by linarith⟩
  have hft : tol < f t := hδ ht_ball
  set z' : R3 := y + t • (z - y)
  have hz'_lt : ‖z' - y‖ < rad * r y := by
    have hrad_r : 0 < rad * r y := mul_pos hrad (hr_pos y)
    have hnorm : ‖z' - y‖ = t * ‖z - y‖ := by
      dsimp [z']
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    rw [hnorm]
    calc t * ‖z - y‖ ≤ t * (rad * r y) := mul_le_mul_of_nonneg_left hz_le ht_pos.le
      _ < 1 * (rad * r y) := mul_lt_mul_of_pos_right ht_lt1 hrad_r
      _ = rad * r y := one_mul _
  let U : Set R3 := {y' | ‖z' - y'‖ < rad * r y'} ∩ {y' | tol < |r z' / r y' - 1|}
  have hU_open : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt ((continuous_const.sub continuous_id).norm) (continuous_const.mul hr_cont)
    · exact isOpen_lt continuous_const
        (((continuous_const.div hr_cont (fun y' => (hr_pos y').ne')).sub continuous_const).abs)
  refine ⟨U, ?_, hU_open, ⟨hz'_lt, hft⟩⟩
  intro y' hy' hmem'
  exact not_le_of_gt hy'.2 (hmem' z' hy'.1.le)

/-- `oGap u > 0` on `oWindow`, with `oGap u ≥ (1 - oZp)^2`. -/
private lemma oGap_pos_on_oWindow {u : ℝ} (hu : u ∈ oWindow) : 0 < oGap u := by
  have hu01 : u ∈ Icc (0 : ℝ) 1 := by
    unfold oWindow oZm oZp at hu
    exact ⟨by norm_num at hu; linarith [hu.1], by norm_num at hu; linarith [hu.2]⟩
  have hu0 : 0 < u := by
    unfold oWindow oZm at hu
    norm_num at hu
    linarith [hu.1]
  have hF := C0.Z.l13Law.2.2.2.2.2.1 u hu01
  set z : ℝ := u ^ (1 / 3 : ℝ)
  have hz3 : z ^ 3 = u := OneSided.C.rpow_third_cube hu0.le
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hu0 _
  have hz_le : z ≤ oZp := by
    have hle : u ≤ oZp ^ 3 := hu.2
    have hr := Real.rpow_le_rpow hu0.le hle (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hozp : (oZp ^ 3) ^ (1 / 3 : ℝ) = oZp := by
      have hp : 0 ≤ oZp := by unfold oZp; norm_num
      rw [← Real.rpow_natCast oZp 3, ← Real.rpow_mul hp]
      norm_num
    rwa [hozp] at hr
  have hgap_eq : oGap u = (1 - z) ^ 2 * (2 + z) / 2 := by
    unfold oGap
    rw [hF, ← hz3]
    ring
  rw [hgap_eq]
  have h1z : 0 < 1 - z := by unfold oZp at hz_le; linarith
  positivity

private lemma lintegral_finset_sum_pc {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih hfs]

/-- Lemma S14 (`T2OPerChargeStatement`): combines `T2OPackingStatement`, `T2OWeightStatement`,
`T2OVariationStatement`, and `T2OOccupancyStatement` to derive the per-charge inequality (G.1). -/
theorem perCharge_of (hP : T2OPackingStatement) (hW : T2OWeightStatement)
    (hV : T2OVariationStatement) (hO : T2OOccupancyStatement) : T2OPerChargeStatement := by
  intro N h P cap decay hN hh hState u hu
  have : IsProbabilityMeasure P := hState.prob
  have : SFinite ν := by unfold Units.space; infer_instance
  have ht : TrialDensity h cap decay := trialDensity_of_rawState hN hh hState
  have hu0 : 0 < u := by
    unfold oWindow oZm at hu
    norm_num at hu
    linarith [hu.1]
  have hu_lt1 : u < 1 := by
    unfold oWindow oZp at hu
    norm_num at hu
    linarith [hu.2]
  have hum : u ∈ Ioo 0 (raw.mass h) := ⟨hu0, hu_lt1.trans_le ht.mass_ge_one⟩
  set r : R3 → ℝ := raw.r h u
  -- Regularity, positivity, gradient bound, and mass identity for r = raw.r h u.
  have hr_cd4 : ContDiff ℝ 4 r := by
    have hcd := (C0.X.l4 hh).2.1
    have hopen : IsOpen {p : ℝ × R3 | p.1 ∈ Ioo 0 (raw.mass h)} :=
      isOpen_Ioo.preimage continuous_fst
    rw [contDiff_iff_contDiffAt]
    intro y
    exact (hcd.contDiffAt (hopen.mem_nhds hum)).comp y
      ((contDiffAt_const (c := u)).prodMk contDiffAt_id)
  have hr_cd1 : ContDiff ℝ 1 r := hr_cd4.of_le (by norm_num)
  have hr_cont : Continuous r := hr_cd1.continuous
  have hr_pos : ∀ y, 0 < r y := fun y => ((C0.X.l4 hh).2.2.1 u hum y).2.2.2.1
  have hr_mass : ∀ y, raw.M h y (r y) = u := fun y => ((C0.X.l4 hh).2.2.1 u hum y).2.2.2.2.1
  have hr_grad : ∀ y, ‖∇ r y‖ ≤ 1 := fun y => ((C0.X.l4 hh).2.2.1 u hum y).2.2.2.2.2.2.2.2.2.1.le
  have hq_eq : raw.q h u = fun y => (r y)⁻¹ := by
    funext y
    unfold Units.q
    rw [ite_eq_left hum]
  -- Measurability of `goodSet r`.
  have hGoodMeas : MeasurableSet (goodSet r) :=
    (isClosed_stableSet hr_cont hr_pos oEps 4 (by norm_num)).measurableSet
  -- Finiteness / real identifications for A4, E, and meanOverlap.
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hB_pos_all⟩ := C0.l7 hh
  obtain ⟨hrep_gradq, _, _, _, hq4_int, _⟩ := hB_pos_all u hu0
  have hgradq_int : Integrable (fun y => ‖∇ (raw.q h u) y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hrep_gradq.1.aestronglyMeasurable).mp hrep_gradq.1
  have hA4_nn : 0 ≤ ∫ y, raw.q h u y ^ 4 ∂ν := integral_nonneg fun _ => by positivity
  have hE_nn : 0 ≤ ∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hA4_enn : (∫⁻ y, ENNReal.ofReal ((r y)⁻¹ ^ 4) ∂ν) =
      ENNReal.ofReal (∫ y, raw.q h u y ^ 4 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hq4_int (ae_of_all _ fun _ => by positivity)]
    simp_rw [hq_eq]
  have hE_enn : (∫⁻ y, ENNReal.ofReal (‖∇ (fun z => (r z)⁻¹) y‖ ^ 2) ∂ν) =
      ENNReal.ofReal (∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgradq_int (ae_of_all _ fun _ => sq_nonneg _), hq_eq]
  obtain ⟨_, _, hMeanOvNN, _, _, hOvInt, _⟩ := T2.B.overlap_of T2.A.trial hN hh hState
  have hOvNN (X : Config N) : 0 ≤ overlapLoss h X := by
    by_cases hInj : Function.Injective X
    · exact (T2.B.l5Config_of T2.A.trial ht hN X hInj).2.2.2.2.2.2.1
    · simp [overlapLoss, hInj]
  have hOv_enn : (∫⁻ X, ENNReal.ofReal (overlapLoss h X) ∂P) =
      ENNReal.ofReal (meanOverlap h P) :=
    (ofReal_integral_eq_lintegral_ofReal hOvInt (ae_of_all _ hOvNN)).symm
  -- Positivity of oGap u, oPackConst, oCL u, oVarConst.
  have hGap_pos : 0 < oGap u := oGap_pos_on_oWindow hu
  have hPack_pos : 0 < oPackConst := by unfold oPackConst oBeta oEll; norm_num
  have hCL_pos : 0 < oCL u := by unfold oCL; positivity
  have hCL_eq : oPackConst = oCL u * (oGap u ^ 2 / 6) := by
    unfold oCL
    field_simp [hGap_pos.ne']
  have hVar_nn : 0 ≤ oVarConst := by unfold oVarConst; norm_num
  -- Continuity & nonnegativity of `packWeight r`.
  have hpw_nn (y x : R3) : 0 ≤ packWeight r y x := by
    unfold packWeight blichfeldtWeight
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hpw_cont : Continuous (fun p : R3 × R3 => packWeight r p.1 p.2) := by
    have hR_pos : ∀ y, 0 < Real.sqrt 2 * oA * r y := fun y => by
      have : (0 : ℝ) < oA := by unfold oA; norm_num
      have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      exact mul_pos (mul_pos ‹_› ‹_›) (hr_pos y)
    have hR_cont : Continuous (fun y => Real.sqrt 2 * oA * r y) := continuous_const.mul hr_cont
    have heq : (fun p : R3 × R3 => packWeight r p.1 p.2) =
        fun p => max (1 - ‖p.1 - p.2‖ ^ 2 / (Real.sqrt 2 * oA * r p.1) ^ 2) 0 := by
      funext p
      unfold packWeight blichfeldtWeight
      rw [ite_eq_left (hR_pos p.1)]
    rw [heq]
    exact Continuous.max
      (continuous_const.sub (((continuous_fst.sub continuous_snd).norm.pow 2).div
        ((hR_cont.comp continuous_fst).pow 2) (fun p => pow_ne_zero 2 (hR_pos p.1).ne')))
      continuous_const
  -- Lower bound on E ∫_ℋ q⁴ M via marginal identity, Lemma S12, Tonelli, and M_y(r(y)) = u.
  let F : R3 → ℝ≥0∞ := fun x =>
    ∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4 * packWeight r y x) ∂ν
  have hF_meas : Measurable F := by
    have hjoint : Measurable (fun p : R3 × R3 =>
        ENNReal.ofReal ((r p.1)⁻¹ ^ 4 * packWeight r p.1 p.2)) :=
      ((((hr_cont.comp continuous_fst).inv₀ (fun p => (hr_pos p.1).ne')).pow 4).mul
        hpw_cont).measurable.ennreal_ofReal
    exact hjoint.lintegral_prod_left'
  have hpack_split (X : Config N) :
      (∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4 * packMass r X y) ∂ν) =
        ∑ i : Fin N, F (X i) := by
    have hpt : ∀ y : R3, ENNReal.ofReal ((r y)⁻¹ ^ 4 * packMass r X y) =
        ∑ i : Fin N, ENNReal.ofReal ((r y)⁻¹ ^ 4 * packWeight r y (X i)) := by
      intro y
      unfold packMass
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by positivity) (hpw_nn y (X i)))]
    simp_rw [hpt]
    refine lintegral_finset_sum_pc (Measure.restrict ν (packSet r)) Finset.univ _ fun i _ => ?_
    exact ((((hr_cont.inv₀ (fun y => (hr_pos y).ne')).pow 4).mul
      (hpw_cont.comp (continuous_id.prodMk continuous_const))).measurable).ennreal_ofReal
  obtain ⟨_, _, _, _, _, _, hMargENN, _⟩ := T2.A.l0a.1 hState
  have hLHS_eq :
      (∫⁻ X, (∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4 * packMass r X y) ∂ν) ∂P) =
        ∫⁻ x, ENNReal.ofReal (h x) * F x ∂ν := by
    simp_rw [hpack_split]
    exact hMargENN F hF_meas
  have hball_meas : Measurable (fun p : R3 × R3 =>
      ENNReal.ofReal (h p.1) *
        ENNReal.ofReal ((r p.2)⁻¹ ^ 4 * (Metric.ball p.2 (r p.2)).indicator (1 : R3 → ℝ) p.1)) := by
    have hopen : IsOpen {p : R3 × R3 | dist p.1 p.2 < r p.2} :=
      isOpen_lt (continuous_fst.dist continuous_snd) (hr_cont.comp continuous_snd)
    have hind_eq : (fun p : R3 × R3 => (Metric.ball p.2 (r p.2)).indicator (1 : R3 → ℝ) p.1) =
        fun p => if dist p.1 p.2 < r p.2 then (1 : ℝ) else 0 := by
      funext p
      by_cases hlt : dist p.1 p.2 < r p.2
      · rw [indicator_of_mem (Metric.mem_ball.mpr hlt), ite_eq_left hlt]; rfl
      · rw [indicator_of_notMem (fun hm => hlt (Metric.mem_ball.mp hm)), ite_eq_right hlt]
    have hind_meas : Measurable (fun p : R3 × R3 =>
        (Metric.ball p.2 (r p.2)).indicator (1 : R3 → ℝ) p.1) := by
      rw [hind_eq]
      exact Measurable.ite hopen.measurableSet measurable_const measurable_const
    exact ((hh.smooth.continuous.measurable.comp measurable_fst).ennreal_ofReal).mul
      (((((hr_cont.comp continuous_snd).inv₀ (fun p => (hr_pos p.2).ne')).pow 4).measurable.mul
        hind_meas).ennreal_ofReal)
  have hlower :
      ENNReal.ofReal ((27 / 25 : ℝ) * u) *
          (∫⁻ y in goodSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4) ∂ν) ≤
        ∫⁻ X, (∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4 * packMass r X y) ∂ν) ∂P := by
    rw [hLHS_eq]
    have hstep1 :
        ENNReal.ofReal (27 / 25 : ℝ) *
            (∫⁻ x, ENNReal.ofReal (h x) *
              (∫⁻ y in goodSet r, ENNReal.ofReal
                ((r y)⁻¹ ^ 4 * (Metric.ball y (r y)).indicator (1 : R3 → ℝ) x) ∂ν) ∂ν) ≤
          ∫⁻ x, ENNReal.ofReal (h x) * F x ∂ν := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [mul_left_comm]
      have hWx := hW r hr_cont hr_pos x
      gcongr
    have hstep2 :
        (∫⁻ x, ENNReal.ofReal (h x) *
            (∫⁻ y in goodSet r, ENNReal.ofReal
              ((r y)⁻¹ ^ 4 * (Metric.ball y (r y)).indicator (1 : R3 → ℝ) x) ∂ν) ∂ν) =
          ENNReal.ofReal u * ∫⁻ y in goodSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4) ∂ν := by
      have hpull_x : ∀ x : R3,
          ENNReal.ofReal (h x) *
              (∫⁻ y in goodSet r, ENNReal.ofReal
                ((r y)⁻¹ ^ 4 * (Metric.ball y (r y)).indicator (1 : R3 → ℝ) x) ∂ν) =
            ∫⁻ y in goodSet r, ENNReal.ofReal (h x) *
              ENNReal.ofReal ((r y)⁻¹ ^ 4 * (Metric.ball y (r y)).indicator (1 : R3 → ℝ) x) ∂ν :=
        fun x => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      simp_rw [hpull_x]
      rw [lintegral_lintegral_swap hball_meas.aemeasurable]
      have hinner (y : R3) :
          (∫⁻ x, ENNReal.ofReal (h x) *
              ENNReal.ofReal ((r y)⁻¹ ^ 4 * (Metric.ball y (r y)).indicator (1 : R3 → ℝ) x) ∂ν) =
            ENNReal.ofReal u * ENNReal.ofReal ((r y)⁻¹ ^ 4) := by
        have hrew : (fun x : R3 => ENNReal.ofReal (h x) *
              ENNReal.ofReal ((r y)⁻¹ ^ 4 * (Metric.ball y (r y)).indicator (1 : R3 → ℝ) x)) =
            fun x => ENNReal.ofReal ((r y)⁻¹ ^ 4) *
              (Metric.ball y (r y)).indicator (fun z => ENNReal.ofReal (h z)) x := by
          funext x
          by_cases hx : x ∈ Metric.ball y (r y)
          · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, mul_one, mul_comm]
          · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, ENNReal.ofReal_zero,
              mul_zero, mul_zero]
        rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator measurableSet_ball,
          ← ofReal_integral_eq_lintegral_ofReal ht.mass_integrable.integrableOn
            (ae_of_all _ fun x => (hh.pos x).le),
          ← C0.Z.raw_ballMass_eq h y (r y), hr_mass y, mul_comm]
      simp_rw [hinner]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hstep2, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)] at hstep1
    exact hstep1
  -- Upper bound on E ∫_ℋ q⁴ M via Lemmas S11 and S10 on P-a.e. injective configurations.
  have hInjAE : ∀ᵐ X : Config N ∂P, Function.Injective X := by
    filter_upwards [hState.ae_all_pair_ne] with X hX i j heq
    by_contra hij
    exact hX i j hij heq
  have hupper :
      (∫⁻ X, (∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4 * packMass r X y) ∂ν) ∂P) ≤
        ENNReal.ofReal (∫ y, raw.q h u y ^ 4 ∂ν) +
          ENNReal.ofReal (oCL u) * ENNReal.ofReal (meanOverlap h P) := by
    have hpt_ae : ∀ᵐ X : Config N ∂P,
        (∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4 * packMass r X y) ∂ν) ≤
          ENNReal.ofReal (∫ y, raw.q h u y ^ 4 ∂ν) +
            ENNReal.ofReal (oCL u) * ENNReal.ofReal (overlapLoss h X) := by
      filter_upwards [hInjAE] with X hInj
      have hD := hP r hr_cont hr_pos X
      have hB := hO ht u hu hN X hInj
      have hterm1 : (∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4) ∂ν) ≤
          ENNReal.ofReal (∫ y, raw.q h u y ^ 4 ∂ν) := by
        rw [← hA4_enn]
        exact setLIntegral_le_lintegral _ _
      have hterm2 :
          ENNReal.ofReal oPackConst *
              (∫⁻ z, ENNReal.ofReal ((r z)⁻¹ ^ 4 * max (occCount r X z - 1) 0) ∂ν) ≤
            ENNReal.ofReal (oCL u) * ENNReal.ofReal (overlapLoss h X) := by
        rw [hCL_eq, ENNReal.ofReal_mul hCL_pos.le, mul_assoc]
        gcongr
      exact hD.trans (add_le_add hterm1 hterm2)
    calc (∫⁻ X, (∫⁻ y in packSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4 * packMass r X y) ∂ν) ∂P)
        ≤ ∫⁻ X, (ENNReal.ofReal (∫ y, raw.q h u y ^ 4 ∂ν) +
            ENNReal.ofReal (oCL u) * ENNReal.ofReal (overlapLoss h X)) ∂P :=
          lintegral_mono_ae hpt_ae
      _ = (∫⁻ _X, ENNReal.ofReal (∫ y, raw.q h u y ^ 4 ∂ν) ∂P) +
            ∫⁻ X, ENNReal.ofReal (oCL u) * ENNReal.ofReal (overlapLoss h X) ∂P :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal (∫ y, raw.q h u y ^ 4 ∂ν) +
            ENNReal.ofReal (oCL u) * ENNReal.ofReal (meanOverlap h P) := by
          rw [lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hOv_enn]
  -- Combine with Lemma S13 (`hV`) via the split `univ = goodSet r ∪ (goodSet r)ᶜ`.
  have hsplit_A4 :
      (∫⁻ y in goodSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4) ∂ν) +
          (∫⁻ y in (goodSet r)ᶜ, ENNReal.ofReal ((r y)⁻¹ ^ 4) ∂ν) =
        ENNReal.ofReal (∫ y, raw.q h u y ^ 4 ∂ν) := by
    rw [← lintegral_union hGoodMeas.compl disjoint_compl_right, union_compl_self,
      Measure.restrict_univ, hA4_enn]
  have hF_var :
      (∫⁻ y in (goodSet r)ᶜ, ENNReal.ofReal ((r y)⁻¹ ^ 4) ∂ν) ≤
        ENNReal.ofReal oVarConst * ENNReal.ofReal (∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν) := by
    rw [← hE_enn]
    exact hV r hr_cd1 hr_pos hr_grad
  have henn_comb :
      ENNReal.ofReal ((27 / 25 : ℝ) * u * ∫ y, raw.q h u y ^ 4 ∂ν) ≤
        ENNReal.ofReal ((∫ y, raw.q h u y ^ 4 ∂ν) + oCL u * meanOverlap h P +
          (27 / 25 : ℝ) * u * (oVarConst * ∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν)) := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (27 / 25) * u), ← hsplit_A4, mul_add]
    have h1 : ENNReal.ofReal ((27 / 25 : ℝ) * u) *
          (∫⁻ y in goodSet r, ENNReal.ofReal ((r y)⁻¹ ^ 4) ∂ν) ≤
        ENNReal.ofReal (∫ y, raw.q h u y ^ 4 ∂ν) +
          ENNReal.ofReal (oCL u) * ENNReal.ofReal (meanOverlap h P) :=
      hlower.trans hupper
    have h2 : ENNReal.ofReal ((27 / 25 : ℝ) * u) *
          (∫⁻ y in (goodSet r)ᶜ, ENNReal.ofReal ((r y)⁻¹ ^ 4) ∂ν) ≤
        ENNReal.ofReal ((27 / 25 : ℝ) * u) *
          (ENNReal.ofReal oVarConst * ENNReal.ofReal (∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν)) := by
      gcongr
    refine (add_le_add h1 h2).trans_eq ?_
    rw [← ENNReal.ofReal_mul hCL_pos.le,
      ← ENNReal.ofReal_add hA4_nn (mul_nonneg hCL_pos.le hMeanOvNN),
      ← ENNReal.ofReal_mul hVar_nn,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (27 / 25) * u),
      ← ENNReal.ofReal_add (add_nonneg hA4_nn (mul_nonneg hCL_pos.le hMeanOvNN))
        (mul_nonneg (by positivity) (mul_nonneg hVar_nn hE_nn))]
  have hreal :
      (27 / 25 : ℝ) * u * (∫ y, raw.q h u y ^ 4 ∂ν) ≤
        (∫ y, raw.q h u y ^ 4 ∂ν) + oCL u * meanOverlap h P +
          (27 / 25 : ℝ) * u * (oVarConst * ∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν) :=
    (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (add_nonneg hA4_nn (mul_nonneg hCL_pos.le hMeanOvNN))
        (mul_nonneg (by positivity) (mul_nonneg hVar_nn hE_nn)))).mp henn_comb
  -- Divide by `(27 / 25) * u > 1`.
  have hfac_gt1 : (1 : ℝ) < (27 / 25 : ℝ) * u := by
    have hu1 : oZm ^ 3 ≤ u := hu.1
    unfold oZm at hu1
    norm_num at hu1 ⊢
    linarith
  have hfac_pos : 0 < (27 / 25 : ℝ) * u := zero_lt_one.trans hfac_gt1
  have hterm_ov : oCL u * meanOverlap h P ≤ ((27 / 25 : ℝ) * u) * (oCL u * meanOverlap h P) :=
    le_mul_of_one_le_left (mul_nonneg hCL_pos.le hMeanOvNN) hfac_gt1.le
  have hscaled :
      ((27 / 25 : ℝ) * u) * ((1 - 25 / (27 * u)) * ∫ y, raw.q h u y ^ 4 ∂ν) ≤
        ((27 / 25 : ℝ) * u) *
          (oVarConst * (∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν) + oCL u * meanOverlap h P) := by
    have hlhs_simp : ((27 / 25 : ℝ) * u) * (1 - 25 / (27 * u)) = (27 / 25 : ℝ) * u - 1 := by
      field_simp [hu0.ne']
    calc ((27 / 25 : ℝ) * u) * ((1 - 25 / (27 * u)) * ∫ y, raw.q h u y ^ 4 ∂ν)
        = (((27 / 25 : ℝ) * u) * (1 - 25 / (27 * u))) * ∫ y, raw.q h u y ^ 4 ∂ν := by ring
      _ = ((27 / 25 : ℝ) * u - 1) * ∫ y, raw.q h u y ^ 4 ∂ν := by rw [hlhs_simp]
      _ ≤ (27 / 25 : ℝ) * u * (oVarConst * ∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν) +
            oCL u * meanOverlap h P := by linarith [hreal]
      _ ≤ (27 / 25 : ℝ) * u * (oVarConst * ∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν) +
            ((27 / 25 : ℝ) * u) * (oCL u * meanOverlap h P) := by linarith [hterm_ov]
      _ = ((27 / 25 : ℝ) * u) *
            (oVarConst * (∫ y, ‖∇ (raw.q h u) y‖ ^ 2 ∂ν) + oCL u * meanOverlap h P) := by ring
  exact le_of_mul_le_mul_left hscaled hfac_pos

end

end LiebOxford.Blueprint.T2O.LO

#print axioms LiebOxford.Blueprint.T2O.LO.perCharge_of
