import LO_T2_B_Helpers

/-!
# Law-Level Overlap Identity from the Configuration Hand-Off (Lemma 5, R1 Wiring)

Proves `overlap_of_config (h1 : T2L1Statement) (h5c : T2L5ConfigStatement) : T2L5Statement`
without `sorry`, discharging referee recommendation R1 before proving the configuration-level
hand-off `T2L5ConfigStatement` and `T2L3Statement`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Gradient BigOperators
open LiebOxford.BlueprintVerify.ObstacleLift
open LiebOxford.Blueprint.OneSided
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

namespace LiebOxford.Blueprint.T2.B

noncomputable section

local notation "ν" => Units.raw.space

/-- R1 wiring theorem: derives the frontier premise `T2L5Statement` from `T2L1Statement` and
`T2L5ConfigStatement` (plus verified C₀ results). -/
theorem overlap_of_config (h1 : T2L1Statement) (h5c : T2L5ConfigStatement) : T2L5Statement := by
  intro N h P cap decay hN hh hState
  have : IsProbabilityMeasure P := hState.prob
  have ht : TrialDensity h cap decay := trialDensity_of_rawState hN hh hState
  let b₀ := raw.pool h
  let Q := raw.Q h
  obtain ⟨hbMeas, hbAdm, hbCap, hbInt⟩ := pool_regularity ht
  obtain ⟨_, hTrial1, hGradSiteMeas, hResMeas, hResGradMeas,
    _, _, hPotBCont, hPotBDecay, _, hCoulB, _, _, _, _,
    hBulkProdInt, _, _, _, _, _, _⟩ := h1 ht
  -- 1. Joint measurability of `overlapLoss h` and `overlapRemainder h`.
  have hWinMeas (i : Fin N) : MeasurableSet {q : Config N × R3 | q.2 ∈ winnerCell h q.1 i} :=
    measurableSet_winnerCell_prod hResMeas i
  have hLossMeas : Measurable (fun X : Config N => overlapLoss h X) := by
    unfold overlapLoss
    refine Measurable.ite (measurableSet_injective_config N) ?_ measurable_const
    refine Finset.measurable_sum _ fun i _ => ?_
    have hldMeas : Measurable (fun q : Config N × R3 => losingDensity h q.1 i q.2) := by
      unfold losingDensity
      have h1m : Measurable (fun q : Config N × R3 => b₀ q.2 * siteResidual h (q.1 i) q.2) :=
        (hbMeas.comp measurable_snd).mul
          (show Measurable ((fun p : R3 × R3 => siteResidual h p.1 p.2) ∘
              fun q : Config N × R3 => (q.1 i, q.2)) from
            hResMeas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd))
      have h2m : Measurable (fun q : Config N × R3 =>
          (1 / 6 : ℝ) * ‖siteResidualGradient h (q.1 i) q.2‖ ^ 2) :=
        measurable_const.mul
          (((show Measurable ((fun p : R3 × R3 => siteResidualGradient h p.1 p.2) ∘
              fun q : Config N × R3 => (q.1 i, q.2)) from
            hResGradMeas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)).norm).pow_const 2)
      exact h1m.add h2m
    have hindMeas : Measurable (fun q : Config N × R3 =>
        ((winnerCell h q.1 i)ᶜ).indicator (losingDensity h q.1 i) q.2) := by
      have heq : (fun q : Config N × R3 =>
          ((winnerCell h q.1 i)ᶜ).indicator (losingDensity h q.1 i) q.2) =
          ({q : Config N × R3 | q.2 ∈ winnerCell h q.1 i}ᶜ).indicator
            (fun q => losingDensity h q.1 i q.2) := by
        funext q
        by_cases hmem : q.2 ∈ winnerCell h q.1 i <;> simp [hmem]
      rw [heq]
      exact hldMeas.indicator (hWinMeas i).compl
    have hintEq : (fun X : Config N => ∫ y in (winnerCell h X i)ᶜ, losingDensity h X i y ∂ν) =
        fun X : Config N => ∫ y, ((winnerCell h X i)ᶜ).indicator (losingDensity h X i) y ∂ν := by
      funext X
      have hcell : MeasurableSet (winnerCell h X i) :=
        (hWinMeas i).preimage (measurable_const.prodMk measurable_id)
      exact (integral_indicator hcell.compl).symm
    rw [hintEq]
    exact hindMeas.stronglyMeasurable.integral_prod_right'.measurable
  have hRemMeas : Measurable (fun X : Config N => overlapRemainder h X) := by
    unfold overlapRemainder
    refine Measurable.ite (measurableSet_injective_config N) ?_ measurable_const
    refine measurable_const.mul ?_
    have hRemFieldMeas : Measurable (fun q : Config N × R3 => remainderField h q.1 q.2) := by
      unfold remainderField
      refine Finset.measurable_sum _ fun i _ => ?_
      have hInner : Measurable (fun q : Config N × R3 =>
          (∑ j ∈ Finset.univ.erase i, coulombGradient (q.1 j) q.2) +
            ∇ (siteTrial h (q.1 i)) q.2 - ∇ (raw.pot b₀) q.2) := by
        have hsum : Measurable (fun q : Config N × R3 =>
            ∑ j ∈ Finset.univ.erase i, coulombGradient (q.1 j) q.2) :=
          Finset.measurable_sum _ fun j _ =>
            show Measurable ((fun p : R3 × R3 => coulombGradient p.1 p.2) ∘
                fun q : Config N × R3 => (q.1 j, q.2)) from
              measurable_coulombGradient.comp
                (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)
        have hst : Measurable (fun q : Config N × R3 => ∇ (siteTrial h (q.1 i)) q.2) :=
          show Measurable ((fun p : R3 × R3 => ∇ (siteTrial h p.1) p.2) ∘
              fun q : Config N × R3 => (q.1 i, q.2)) from
            hGradSiteMeas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
        have hpb : Measurable (fun q : Config N × R3 => ∇ (raw.pot b₀) q.2) :=
          (OneSided.S.gradient_continuous hPotBCont).measurable.comp measurable_snd
        exact (hsum.add hst).sub hpb
      have heq : (fun q : Config N × R3 =>
          (winnerCell h q.1 i).indicator (fun z =>
            (∑ j ∈ Finset.univ.erase i, coulombGradient (q.1 j) z) +
              ∇ (siteTrial h (q.1 i)) z - ∇ (raw.pot b₀) z) q.2) =
          {q : Config N × R3 | q.2 ∈ winnerCell h q.1 i}.indicator (fun q =>
            (∑ j ∈ Finset.univ.erase i, coulombGradient (q.1 j) q.2) +
              ∇ (siteTrial h (q.1 i)) q.2 - ∇ (raw.pot b₀) q.2) := by
        funext q
        by_cases hmem : q.2 ∈ winnerCell h q.1 i <;> simp [hmem]
      rw [heq]
      exact hInner.indicator (hWinMeas i)
    exact (hRemFieldMeas.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  -- 2. Pointwise nonnegativity of `overlapLoss h` and `overlapRemainder h`.
  have hLossNN (X : Config N) : 0 ≤ overlapLoss h X := by
    by_cases hInj : Function.Injective X
    · exact (h5c ht hN X hInj).2.2.2.2.2.2.1
    · simp [overlapLoss, hInj]
  have hRemNN (X : Config N) : 0 ≤ overlapRemainder h X := by
    by_cases hInj : Function.Injective X
    · exact (h5c ht hN X hInj).2.2.2.2.2.2.2.1
    · simp [overlapRemainder, hInj]
  have hMeanOverlapNN : 0 ≤ meanOverlap h P := integral_nonneg hLossNN
  have hMeanRemNN : 0 ≤ ∫ X, overlapRemainder h X ∂P := integral_nonneg hRemNN
  -- 3. Integrability and expectation of `fieldEnergy h`.
  let C_pot := 2 * greenBound (raw.mass h) decay 1
  have hCpotNN : 0 ≤ C_pot := by
    have hm : 0 ≤ raw.mass h := by linarith [ht.mass_ge_one]
    have hd : 0 ≤ decay := hh.decay_pos.le
    dsimp [C_pot, greenBound]; norm_num; positivity
  have hPotBBdd (x : R3) : |raw.pot b₀ x| ≤ C_pot :=
    (hPotBDecay x).1.trans (div_le_self hCpotNN (by linarith [norm_nonneg x]))
  have hPotBSumInt : Integrable (fun X : Config N => ∑ i : Fin N, raw.pot b₀ (X i)) P := by
    refine integrable_finsetSum _ fun i _ => ?_
    refine (integrable_const C_pot).mono'
      (hPotBCont.continuous.comp (continuous_apply i)).aestronglyMeasurable
      (ae_of_all _ fun X => ?_)
    exact hPotBBdd (X i)
  have hPotBMulInt : Integrable (fun x : R3 => h x * raw.pot b₀ x) ν := by
    refine (ht.mass_integrable.const_mul C_pot).mono'
      (hh.smooth.continuous.measurable.mul hPotBCont.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh.pos x).le, mul_comm C_pot]
    exact mul_le_mul_of_nonneg_left (hPotBBdd x) (hh.pos x).le
  have hPotBMarg : (∫ X : Config N, (∑ i : Fin N, raw.pot b₀ (X i)) ∂P) =
      ∫ x : R3, h x * raw.pot b₀ x ∂ν := by
    rw [hState.marginal_sum (raw.pot b₀) (raw_dx_mul_integrable_iff.mpr hPotBMulInt),
      raw_dx_mul_integral]
  have hPairInt : Integrable pairSum P := hState.coulomb_integrable
  have hSubInt : Integrable (fun X : Config N => pairSum X - ∑ i : Fin N, raw.pot b₀ (X i)) P :=
    hPairInt.sub hPotBSumInt
  have hFieldInt : Integrable (fieldEnergy h) P :=
    hSubInt.add (integrable_const (raw.energy b₀))
  have hFieldVal : (∫ X : Config N, fieldEnergy h X ∂P) =
      pairEnergy P - (∫ x : R3, h x * raw.pot b₀ x ∂ν) + raw.energy b₀ := by
    change (∫ X : Config N, (pairSum X - ∑ i : Fin N, raw.pot b₀ (X i)) + raw.energy b₀ ∂P) = _
    rw [integral_add hSubInt (integrable_const (raw.energy b₀)),
      integral_sub hPairInt hPotBSumInt, hPotBMarg, integral_const, probReal_univ, one_smul]
    rfl
  -- 4. Integrability and expectation of `∑ i, siteCost h (X i)`.
  have hSiteCostMeas : Measurable (siteCost h) := by
    unfold siteCost
    have hm1 : Measurable (fun x : R3 => (1 / 6 : ℝ) * ∫ y, ‖∇ (siteTrial h x) y‖ ^ 2 ∂ν) :=
      measurable_const.mul (hGradSiteMeas.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
    have hm2 : Measurable (fun x : R3 => ∫ y, b₀ y * siteResidual h x y ∂ν) :=
      ((hbMeas.comp measurable_snd).mul hResMeas).stronglyMeasurable.integral_prod_right'.measurable
    exact hm1.add hm2
  have hSiteCostNN (x : R3) : 0 ≤ siteCost h x := by
    unfold siteCost
    refine add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)) ?_
    refine integral_nonneg fun y => mul_nonneg (hbCap y).1 ?_
    by_cases hxy : y = x
    · simp [siteResidual, hxy]
    · exact ((hTrial1 x).2.2.1 y hxy).2
  have hResProd := siteResidual_prod_integrates ht hResMeas
  have hTerm1Int : Integrable (fun x : R3 => (1 / 6 : ℝ) * (h x * ∫ y, ‖∇ (siteTrial h x) y‖ ^ 2 ∂ν)) ν := by
    refine (hBulkProdInt.integral_prod_left.const_mul (1 / 6)).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [integral_const_mul]
  have hTerm1Val : (∫ x : R3, (1 / 6 : ℝ) * (h x * ∫ y, ‖∇ (siteTrial h x) y‖ ^ 2 ∂ν) ∂ν) =
      bulkSelfEnergy h := by
    unfold bulkSelfEnergy
    rw [integral_const_mul, integral_prod _ hBulkProdInt]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [integral_const_mul]
  have hTerm2Int : Integrable (fun x : R3 => h x * ∫ y, b₀ y * siteResidual h x y ∂ν) ν := by
    refine hResProd.1.integral_prod_left.congr (ae_of_all _ fun x => ?_)
    dsimp only
    have he : (fun y => h x * b₀ y * siteResidual h x y) = fun y => h x * (b₀ y * siteResidual h x y) := by
      funext y; ring
    rw [he, integral_const_mul]
  have hTerm2Val : (∫ x : R3, h x * ∫ y, b₀ y * siteResidual h x y ∂ν ∂ν) =
      ∫ y, b₀ y * Q y ∂ν := by
    rw [← hResProd.2, integral_prod _ hResProd.1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    change h x * ∫ y, b₀ y * siteResidual h x y ∂ν = ∫ y, h x * b₀ y * siteResidual h x y ∂ν
    have he : (fun y => h x * b₀ y * siteResidual h x y) = fun y => h x * (b₀ y * siteResidual h x y) := by
      funext y; ring
    rw [he, integral_const_mul]
  have hSiteMulEq (x : R3) :
      h x * siteCost h x =
        (1 / 6 : ℝ) * (h x * ∫ y, ‖∇ (siteTrial h x) y‖ ^ 2 ∂ν) +
        h x * ∫ y, b₀ y * siteResidual h x y ∂ν := by
    unfold siteCost
    ring
  have hSiteMulInt : Integrable (fun x : R3 => h x * siteCost h x) ν := by
    simp_rw [hSiteMulEq]
    exact hTerm1Int.add hTerm2Int
  have hSiteMulVal : (∫ x : R3, h x * siteCost h x ∂ν) =
      bulkSelfEnergy h + ∫ y, b₀ y * Q y ∂ν := by
    simp_rw [hSiteMulEq]
    rw [integral_add hTerm1Int hTerm2Int, hTerm1Val, hTerm2Val]
  have hSiteCostSum : Integrates P (fun X : Config N => ∑ i : Fin N, siteCost h (X i))
      (bulkSelfEnergy h + ∫ y, b₀ y * Q y ∂ν) := by
    rw [← hSiteMulVal]
    exact rawState_integrates_sum_nonneg hState hSiteCostMeas hSiteCostNN hSiteMulInt
  -- 5. Almost-everywhere configuration identity gives integrability of `overlapLoss` and
  -- `overlapRemainder`, and integrates to the law-level identity.
  have hInjAE : ∀ᵐ X : Config N ∂P, Function.Injective X := by
    filter_upwards [hState.ae_all_pair_ne] with X hX i j heq
    by_contra hij
    exact hX i j hij heq
  have hSumAE : ∀ᵐ X : Config N ∂P,
      overlapLoss h X + overlapRemainder h X =
        fieldEnergy h X + ∑ i : Fin N, siteCost h (X i) := by
    filter_upwards [hInjAE] with X hInj
    have hId := (h5c ht hN X hInj).2.2.2.2.2.2.2.2.2
    linarith
  have hRhsInt : Integrable (fun X : Config N =>
      fieldEnergy h X + ∑ i : Fin N, siteCost h (X i)) P :=
    hFieldInt.add hSiteCostSum.1
  have hLossInt : Integrable (overlapLoss h) P := by
    refine hRhsInt.mono' hLossMeas.aestronglyMeasurable ?_
    filter_upwards [hSumAE] with X hX
    rw [Real.norm_of_nonneg (hLossNN X)]
    linarith [hRemNN X]
  have hRemInt : Integrable (overlapRemainder h) P := by
    refine hRhsInt.mono' hRemMeas.aestronglyMeasurable ?_
    filter_upwards [hSumAE] with X hX
    rw [Real.norm_of_nonneg (hRemNN X)]
    linarith [hLossNN X]
  have hIntEq : meanOverlap h P + (∫ X, overlapRemainder h X ∂P) =
      (pairEnergy P - (∫ x, h x * raw.pot b₀ x ∂ν) + raw.energy b₀) +
        (bulkSelfEnergy h + ∫ y, b₀ y * Q y ∂ν) := by
    unfold meanOverlap
    rw [← integral_add hLossInt hRemInt, integral_congr_ae hSumAE,
      integral_add hFieldInt hSiteCostSum.1, hFieldVal, hSiteCostSum.2]
  have hCoulH : CoulombIntegrable (raw.dxDensity h) := hState.coulombIntegrable_rho
  have hExpand := raw_energy_sub_expand hCoulH hCoulB.1
  have hMain : raw.energy h - pairEnergy P =
      twoSidedCost h - meanOverlap h P - ∫ X, overlapRemainder h X ∂P := by
    unfold twoSidedCost
    change raw.energy h - pairEnergy P =
      raw.energy (h - b₀) + bulkSelfEnergy h + (∫ y, b₀ y * Q y ∂ν) -
        meanOverlap h P - ∫ X, overlapRemainder h X ∂P
    linarith [hExpand, hIntEq]
  exact ⟨hMain, hMeanRemNN, hMeanOverlapNN, hLossMeas, hRemMeas, hLossInt, hRemInt,
    hFieldInt, hSiteCostSum⟩

end

end LiebOxford.Blueprint.T2.B
