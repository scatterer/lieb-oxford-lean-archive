import LO_T2_B_L3

/-!
# Configuration-Level Voronoi-Max Overlap Identity (Lemma 5, Hand-Off `T2L5ConfigStatement`)

Proves `l5Config_of (h1 : T2L1Statement) : T2L5ConfigStatement` from `T2L1Statement`,
the verified `l3 : T2L3Statement`, and `C0.Z.l13`.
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

/-! ### `DecayingTest` constructors and closure operations -/

private lemma decayingTest_of_contDiff_one {g : R3 → ℝ} (hg : ContDiff ℝ 1 g)
    (hmem : MemLp (∇ g) 2 ν) (hsq : Integrable (fun y => ‖∇ g y‖ ^ 2) ν)
    (hdec : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |g y| ≤ C / (1 + ‖y‖)) :
    DecayingTest g (∇ g) := by
  have hlocLip : LocalLipschitzOn g univ := by
    intro y _
    obtain ⟨K, hK⟩ := (isCompact_closedBall y 1).exists_bound_of_continuousOn
      (hg.continuous_fderiv one_ne_zero).continuousOn
    have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hK y (Metric.mem_closedBall_self zero_le_one))
    refine ⟨Metric.ball y 1, Real.toNNReal K, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
      subset_univ _, ?_⟩
    intro a ha b hb
    rw [edist_dist, edist_dist]
    have hmvt := (convex_ball y 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg.differentiable one_ne_zero z)
      (fun z hz => hK z (Metric.ball_subset_closedBall hz)) hb ha
    have hle : dist (g a) (g b) ≤ K * dist a b := by
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hmvt
    calc
      ENNReal.ofReal (dist (g a) (g b)) ≤ ENNReal.ofReal (K * dist a b) :=
        ENNReal.ofReal_le_ofReal hle
      _ = (Real.toNNReal K : ℝ≥0∞) * ENNReal.ofReal (dist a b) := by
          rw [ENNReal.ofReal_mul hK_nn]; rfl
  have hline : LineGradientOn g (∇ g) univ :=
    ae_of_all _ fun y j => hasDerivAt_line_of_differentiableAt (hg.differentiable one_ne_zero y) j
  have hweak : WeakGradientOn g (∇ g) univ :=
    weakGradientOn_of_lineGradientOn isOpen_univ hlocLip
      (by rw [Measure.restrict_univ]; exact (OneSided.S.gradient_continuous hg).aestronglyMeasurable)
      hline
  exact ⟨hg.continuous, hlocLip, hweak, hmem, hsq, hdec⟩

private lemma decayingTest_zero : DecayingTest (fun _ => (0 : ℝ)) (fun _ => (0 : R3)) := by
  refine ⟨continuous_const, fun y _ => ⟨univ, 0, isOpen_univ, mem_univ y, subset_rfl,
      (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩,
    ⟨aestronglyMeasurable_zero, fun f _ _ _ j => ?_⟩,
    MemLp.zero, by simp, ⟨0, le_rfl, fun y => by simp⟩⟩
  simp [Integrates]

private lemma decayingTest_add {g₁ g₂ : R3 → ℝ} {G₁ G₂ : R3 → R3}
    (h1 : DecayingTest g₁ G₁) (h2 : DecayingTest g₂ G₂) :
    DecayingTest (fun y => g₁ y + g₂ y) (fun y => G₁ y + G₂ y) := by
  obtain ⟨hc1, hlip1, hw1, hm1, hsq1, C1, hC1, hd1⟩ := h1
  obtain ⟨hc2, hlip2, hw2, hm2, hsq2, C2, hC2, hd2⟩ := h2
  have hlip : LocalLipschitzOn (fun y => g₁ y + g₂ y) univ := by
    intro y hy
    obtain ⟨U₁, K₁, hU₁, hy₁, _, hL₁⟩ := hlip1 y hy
    obtain ⟨U₂, K₂, hU₂, hy₂, _, hL₂⟩ := hlip2 y hy
    refine ⟨U₁ ∩ U₂, K₁ + K₂, hU₁.inter hU₂, ⟨hy₁, hy₂⟩, subset_univ _, ?_⟩
    intro a ha b hb
    rw [edist_dist, edist_dist]
    have ha1 := hL₁.dist_le_mul a ha.1 b hb.1
    have ha2 := hL₂.dist_le_mul a ha.2 b hb.2
    rw [Real.dist_eq] at ha1 ha2 ⊢
    have htri : |(g₁ a + g₂ a) - (g₁ b + g₂ b)| ≤ (↑(K₁ + K₂) : ℝ) * dist a b := by
      have h := abs_add_le (g₁ a - g₁ b) (g₂ a - g₂ b)
      rw [show (g₁ a - g₁ b) + (g₂ a - g₂ b) = (g₁ a + g₂ a) - (g₁ b + g₂ b) by ring] at h
      push_cast; linarith
    calc
      ENNReal.ofReal |(g₁ a + g₂ a) - (g₁ b + g₂ b)|
        ≤ ENNReal.ofReal ((↑(K₁ + K₂) : ℝ) * dist a b) := ENNReal.ofReal_le_ofReal htri
      _ = ((K₁ + K₂ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (dist a b) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have hw : WeakGradientOn (fun y => g₁ y + g₂ y) (fun y => G₁ y + G₂ y) univ := by
    refine ⟨hw1.1.add hw2.1, fun f hf hcs htsupp j => ?_⟩
    obtain ⟨h1a, h1b, h1e⟩ := hw1.2 f hf hcs htsupp j
    obtain ⟨h2a, h2b, h2e⟩ := hw2.2 f hf hcs htsupp j
    have hadd_r : (fun y => (g₁ y + g₂ y) * (∇ f y).ofLp j) =
        fun y => g₁ y * (∇ f y).ofLp j + g₂ y * (∇ f y).ofLp j := by funext y; ring
    have hadd_l : (fun y => (G₁ y + G₂ y).ofLp j * f y) =
        fun y => (G₁ y).ofLp j * f y + (G₂ y).ofLp j * f y := by
      funext y; simp only [PiLp.add_apply]; ring
    refine ⟨hadd_r ▸ h1a.add h2a, hadd_l ▸ h1b.add h2b, ?_⟩
    rw [hadd_l, hadd_r, integral_add h1b h2b, integral_add h1a h2a, h1e, h2e]
    ring
  have hmem : MemLp (fun y => G₁ y + G₂ y) 2 ν := hm1.add hm2
  have hsq : Integrable (fun y => ‖G₁ y + G₂ y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  refine ⟨hc1.add hc2, hlip, hw, hmem, hsq, C1 + C2, add_nonneg hC1 hC2, fun y => ?_⟩
  calc
    |g₁ y + g₂ y| ≤ |g₁ y| + |g₂ y| := abs_add_le _ _
    _ ≤ C1 / (1 + ‖y‖) + C2 / (1 + ‖y‖) := add_le_add (hd1 y) (hd2 y)
    _ = (C1 + C2) / (1 + ‖y‖) := (add_div _ _ _).symm

private lemma decayingTest_sub {g₁ g₂ : R3 → ℝ} {G₁ G₂ : R3 → R3}
    (h1 : DecayingTest g₁ G₁) (h2 : DecayingTest g₂ G₂) :
    DecayingTest (fun y => g₁ y - g₂ y) (fun y => G₁ y - G₂ y) := by
  have hneg : DecayingTest (fun y => -g₂ y) (fun y => -G₂ y) := by
    obtain ⟨hc2, hlip2, hw2, hm2, hsq2, C2, hC2, hd2⟩ := h2
    refine ⟨hc2.neg, ?_, ?_, hm2.neg, by simpa using hsq2, C2, hC2, fun y => by simpa using hd2 y⟩
    · intro y hy
      obtain ⟨U, K, hU, hyU, hUsub, hL⟩ := hlip2 y hy
      refine ⟨U, K, hU, hyU, hUsub, fun a ha b hb => ?_⟩
      simpa only [edist_neg_neg] using hL ha hb
    · refine ⟨hw2.1.neg, fun f hf hcs htsupp j => ?_⟩
      obtain ⟨ha, hb, he⟩ := hw2.2 f hf hcs htsupp j
      have hr : (fun y => (-g₂ y) * (∇ f y).ofLp j) = fun y => -(g₂ y * (∇ f y).ofLp j) := by
        funext y; ring
      have hl : (fun y => (-G₂ y).ofLp j * f y) = fun y => -((G₂ y).ofLp j * f y) := by
        funext y; simp
      refine ⟨hr ▸ ha.neg, hl ▸ hb.neg, ?_⟩
      rw [hl, hr, integral_neg, integral_neg, he]
  simpa only [sub_eq_add_neg] using decayingTest_add h1 hneg

private lemma decayingTest_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {g : ι → R3 → ℝ} {G : ι → R3 → R3} (h : ∀ i ∈ s, DecayingTest (g i) (G i)) :
    DecayingTest (fun y => ∑ i ∈ s, g i y) (fun y => ∑ i ∈ s, G i y) := by
  induction s using Finset.induction_on with
  | empty => simpa using decayingTest_zero
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hsum := decayingTest_add h1 h2
    simpa only [Finset.sum_insert ha] using hsum

private lemma continuous_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → R3 → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y => s.sup' hs (fun i => f i y)) := by
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s ha ih =>
    by_cases hs' : s.Nonempty
    · have heq : (fun y => (Finset.cons a s ha).sup' hs (fun i => f i y)) =
          fun y => max (f a y) (s.sup' hs' (fun i => f i y)) := by
        funext y; exact Finset.sup'_cons hs' (fun i => f i y)
      rw [heq]
      exact (hf a (Finset.mem_cons_self a s)).max
        (ih hs' fun i hi => hf i (Finset.mem_cons_of_mem hi))
    · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hs_eq
      simpa using hf a (Finset.mem_cons_self a _)

/-! ### Symmetry helper for unordered pair sums -/

private lemma sum_erase_coulombKernel_eq_two_mul_pairSum {N : ℕ} (X : Config N) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, coulombKernel (X i) (X j)) = 2 * pairSum X := by
  have hpart (i : Fin N) :
      (∑ j ∈ Finset.univ.erase i, coulombKernel (X i) (X j)) =
        (∑ j ∈ Finset.Ioi i, coulombKernel (X i) (X j)) +
        (∑ j ∈ Finset.Iio i, coulombKernel (X i) (X j)) := by
    have hunion : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Ioi, Finset.mem_Iio]
      exact ne_iff_lt_or_gt.trans or_comm
    have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 => by
        rw [Finset.mem_Ioi] at hj1; rw [Finset.mem_Iio] at hj2; exact lt_asymm hj1 hj2
    rw [hunion, Finset.sum_union hdisj]
  simp_rw [hpart, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.Iio i, coulombKernel (X i) (X j)) = pairSum X := by
    calc
      (∑ i : Fin N, ∑ j ∈ Finset.Iio i, coulombKernel (X i) (X j))
        = ∑ i : Fin N, ∑ j : Fin N, if j < i then coulombKernel (X i) (X j) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext j; simp
      _ = ∑ j : Fin N, ∑ i : Fin N, if j < i then coulombKernel (X i) (X j) else 0 :=
            Finset.sum_comm
      _ = ∑ j : Fin N, ∑ i ∈ Finset.Ioi j, coulombKernel (X j) (X i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            refine Finset.sum_congr (by ext i; simp) fun i _ => ?_
            unfold coulombKernel; rw [norm_sub_rev]
      _ = pairSum X := rfl
  unfold pairSum at hswap ⊢
  linarith

/-! ### Main configuration-level theorem `l5Config_of` -/

set_option maxHeartbeats 600000 in
/-- Configuration-level Lemma 5 (`T2L5ConfigStatement`), derived from `T2L1Statement`,
the verified `l3 : T2L3Statement`, and `C0.Z.l13`. -/
theorem l5Config_of (h1 : T2L1Statement) : T2L5ConfigStatement := by
  intro h cap decay ht N hN X hInj
  let b₀ := raw.pool h
  let M : ℝ := (3 / 2 : ℝ) * cap ^ (1 / 3 : ℝ)
  have hM_pos : 0 < M := by
    have hc := ht.positive.cap_pos
    dsimp [M]; positivity
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨hbMeas, hbAdm, hbCap, hbInt⟩ := pool_regularity ht
  obtain ⟨_, hTrial1, _, hResMeas, _,
    _, _, hPotBCont, hPotBDecay, _, _, hGradPotBMemLp, hGradPotBSq, hEnergyB, hWeakB, _⟩ := h1 ht
  -- `DecayingTest` for `siteTrial h (X i)` and `raw.pot b₀`.
  have hSiteDec (i : Fin N) : DecayingTest (siteTrial h (X i)) (∇ (siteTrial h (X i))) := by
    obtain ⟨hc1, hbdd, hleK, _, hmem, hsq, _⟩ := hTrial1 (X i)
    refine decayingTest_of_contDiff_one hc1 hmem hsq
      ⟨max M 1 * (2 + ‖X i‖), by positivity, fun y => ?_⟩
    rw [abs_of_nonneg (hbdd y).1]
    by_cases hy : ‖y - X i‖ ≤ 1
    · have h1y : 1 + ‖y‖ ≤ 2 + ‖X i‖ := by
        have htri : ‖y‖ ≤ ‖y - X i‖ + ‖X i‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - X i) (X i)
        linarith
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul ((hbdd y).2.trans (le_max_left M 1)) h1y (by positivity) (by positivity)
    · have hgt : 1 < ‖y - X i‖ := lt_of_not_ge hy
      have hne_xi : y ≠ X i := fun he => by subst he; simp at hgt; linarith
      have h1y : 1 + ‖y‖ ≤ (2 + ‖X i‖) * ‖y - X i‖ := by
        have htri : ‖y‖ ≤ ‖y - X i‖ + ‖X i‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - X i) (X i)
        nlinarith [norm_nonneg (X i)]
      have hle : siteTrial h (X i) y ≤ ‖y - X i‖⁻¹ := by
        simpa only [coulombKernel, norm_sub_rev (X i) y] using (hleK y hne_xi).1
      rw [le_div_iff₀ (by positivity)]
      calc
        siteTrial h (X i) y * (1 + ‖y‖) ≤ ‖y - X i‖⁻¹ * ((2 + ‖X i‖) * ‖y - X i‖) :=
          mul_le_mul hle h1y (by positivity) (by positivity)
        _ = 1 * (2 + ‖X i‖) := by field_simp [(show (0 : ℝ) < ‖y - X i‖ by linarith).ne']
        _ ≤ max M 1 * (2 + ‖X i‖) := mul_le_mul_of_nonneg_right (le_max_right M 1) (by positivity)
  let C_potB : ℝ := 2 * greenBound (raw.mass h) decay 1
  have hCpotB_nn : 0 ≤ C_potB := by
    have hm : 0 ≤ raw.mass h := by linarith [ht.mass_ge_one]
    have hd : 0 ≤ decay := ht.positive.decay_pos.le
    dsimp [C_potB, greenBound]; norm_num; positivity
  have hPotBDec : DecayingTest (raw.pot b₀) (∇ (raw.pot b₀)) :=
    decayingTest_of_contDiff_one hPotBCont hGradPotBMemLp hGradPotBSq
      ⟨C_potB, hCpotB_nn, fun y => (hPotBDecay y).1⟩
  -- 1. Winner cell partition properties.
  have hWinMeas (i : Fin N) : MeasurableSet (winnerCell h X i) :=
    (measurableSet_winnerCell_prod hResMeas i).preimage (measurable_const.prodMk measurable_id)
  have hWinSelf (i : Fin N) : X i ∈ winnerCell h X i := Or.inl rfl
  have hWinDisj : Pairwise (fun i j : Fin N => Disjoint (winnerCell h X i) (winnerCell h X j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    rcases hyi with rfl | ⟨hne_i, hmax_i, hlt_i⟩
    · rcases hyj with heq | ⟨hne_j, _, _⟩
      · exact hij (hInj heq)
      · exact hne_j i rfl
    · rcases hyj with rfl | ⟨_, hmax_j, hlt_j⟩
      · exact hne_i j rfl
      · rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact not_lt_of_ge (hmax_i j) (hlt_j i hlt)
        · exact not_lt_of_ge (hmax_j i) (hlt_i j hgt)
  have hWinCover : (⋃ i : Fin N, winnerCell h X i) = univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hex : ∃ i : Fin N, y = X i
    · obtain ⟨i, rfl⟩ := hex
      exact ⟨i, hWinSelf i⟩
    · push Not at hex
      let m := Finset.univ.sup' hne (fun j : Fin N => siteResidual h (X j) y)
      let S := Finset.univ.filter (fun j : Fin N => siteResidual h (X j) y = m)
      have hSne : S.Nonempty := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin N => siteResidual h (X j) y)
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
      let i := S.min' hSne
      have hiS : i ∈ S := Finset.min'_mem S hSne
      have hi_eq : siteResidual h (X i) y = m := (Finset.mem_filter.mp hiS).2
      refine ⟨i, Or.inr ⟨hex, fun j => ?_, fun j hji => ?_⟩⟩
      · rw [hi_eq]; exact Finset.le_sup' (fun k : Fin N => siteResidual h (X k) y) (Finset.mem_univ j)
      · have hjle : siteResidual h (X j) y ≤ m :=
          Finset.le_sup' (fun k : Fin N => siteResidual h (X k) y) (Finset.mem_univ j)
        have hjne : siteResidual h (X j) y ≠ m := by
          intro hjeq
          have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjeq⟩
          exact not_lt_of_ge (Finset.min'_le S j hjS) hji
        rw [hi_eq]
        exact lt_of_le_of_ne hjle hjne
  -- Finite source for `b₀ dν`.
  let μb : FiniteSource :=
    ⟨raw.space.withDensity (fun y => ENNReal.ofReal (b₀ y)), 0,
      ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal hbInt (ae_of_all _ fun y => (hbCap y).1)]
        exact ENNReal.ofReal_lt_top⟩,
      inferInstance⟩
  have hμb_compact : ∀ f : R3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      SourcePair μb (∇ (raw.pot b₀)) f (∇ f) := by
    intro f hf hcs
    have hwp := hWeakB f hf hcs
    have hint_pos : Integrable f μb.pos := by
      dsimp only [μb]
      have hdens : (fun y => ENNReal.ofReal (b₀ y)) = fun y => ((Real.toNNReal (b₀ y) : ℝ≥0) : ℝ≥0∞) := rfl
      rw [hdens, integrable_withDensity_iff_integrable_smul hbMeas.real_toNNReal]
      refine hwp.1.congr (ae_of_all _ fun y => ?_)
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (hbCap y).1, smul_eq_mul]
      rfl
    have heq_pos : (∫ y, f y ∂μb.pos) = ∫ y, b₀ y * f y ∂ν := by
      dsimp only [μb]
      rw [integral_withDensity_eq_integral_toReal_smul hbMeas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [ENNReal.toReal_ofReal (hbCap y).1, smul_eq_mul]
      rfl
    refine ⟨hint_pos, integrable_zero_measure, hwp.2.1, ?_⟩
    rw [integral_zero_measure, sub_zero, heq_pos]
    exact hwp.2.2
  -- 2. Main regularized shell identities (5.2) at every `SmallShells cap X ε`.
  have hReg : ∀ ε : ℝ, SmallShells cap X ε →
      (∀ i : Fin N, Metric.closedBall (X i) ε ⊆ winnerCell h X i ∧
        regularWinner h X ε i = winnerCell h X i ∧
        Integrable (siteTrial h (X i)) (shellMeasure (X i) ε) ∧
        Integrable (raw.pot b₀) (shellMeasure (X i) ε)) ∧
      (∀ y : R3, 0 ≤ regularMax h X ε y) ∧
      (∀ i : Fin N, ∀ y ∈ (winnerCell h X i)ᶜ,
        regularBranch h (X i) ε y = siteResidual h (X i) y ∧
        shellGradient (X i) ε y - ∇ (siteTrial h (X i)) y = siteResidualGradient h (X i) y) ∧
      DecayingTest (regularField h X ε) (regularFieldGradient h X ε) ∧
      DecayingTest (regularMax h X ε) (regularMaxGradient h X ε) ∧
      Integrable (fun y => b₀ y * regularMax h X ε y) ν ∧
      Integrates ν (fun y => ‖regularFieldGradient h X ε y - regularMaxGradient h X ε y‖ ^ 2)
        (6 * overlapRemainder h X) ∧
      let s := fun i : Fin N => ∫ y, siteTrial h (X i) y ∂shellMeasure (X i) ε
      (1 / 6) * (∫ y, ‖regularFieldGradient h X ε y‖ ^ 2 ∂ν) - (N : ℝ) / (2 * ε) =
        pairSum X - (∑ i : Fin N, ∫ y, raw.pot b₀ y ∂shellMeasure (X i) ε) + raw.energy b₀ ∧
      Integrates ν (fun y => inner ℝ (regularFieldGradient h X ε y) (regularMaxGradient h X ε y))
        (3 * ((N : ℝ) / ε - (∑ i : Fin N, s i) - ∫ y, b₀ y * regularMax h X ε y ∂ν)) ∧
      (1 / 6) * (∫ y, ‖regularMaxGradient h X ε y‖ ^ 2 ∂ν) =
        (N : ℝ) / (2 * ε) - (∑ i : Fin N, s i) +
          (1 / 6) * (∑ i : Fin N, ∫ y, ‖∇ (siteTrial h (X i)) y‖ ^ 2 ∂ν) -
          (1 / 6) * (∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ,
            ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν) := by
    intro ε hε
    obtain ⟨hε_pos, hε_one, hε_pair⟩ := hε
    -- Show `ε⁻¹ - M > 0` and on `closedBall (X i) ε`, branch `i` strictly beats all `j ≠ i`.
    have hInv_gt_M : M < ε⁻¹ := by
      by_cases hN1 : N = 1
      · have h1 := hε_one hN1
        have hpos : 0 < 4 * M + 1 := by linarith
        have hlt : 4 * M + 1 < ε⁻¹ := (lt_inv_comm₀ hpos hε_pos).mpr h1
        linarith
      · have hN2 : 2 ≤ N := by omega
        let i0 : Fin N := ⟨0, hN⟩
        let i1 : Fin N := ⟨1, by omega⟩
        have hne01 : i0 ≠ i1 := by intro h; simp [i0, i1] at h
        have hd_pos : 0 < ‖X i0 - X i1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hne01 (hInj he))
        have h2 := (hε_pair i0 i1 hne01).2
        have hpos : 0 < 4 * M + 4 / ‖X i0 - X i1‖ := by positivity
        have hlt : 4 * M + 4 / ‖X i0 - X i1‖ < ε⁻¹ := by
          rw [lt_inv_comm₀ hpos hε_pos]; exact h2
        have h4d : 0 < 4 / ‖X i0 - X i1‖ := by positivity
        linarith
    have hball_win (i : Fin N) (y : R3) (hy : y ∈ Metric.closedBall (X i) ε) :
        0 < regularBranch h (X i) ε y ∧
        (∀ j : Fin N, j ≠ i →
          ε < ‖y - X j‖ ∧
          regularBranch h (X j) ε y < regularBranch h (X i) ε y ∧
          siteResidual h (X j) y < regularBranch h (X i) ε y) := by
      have hy_le : ‖y - X i‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have hbi_ge : ε⁻¹ - M ≤ regularBranch h (X i) ε y := by
        unfold regularBranch shellPotential
        rw [max_eq_left hy_le]
        have hle : siteTrial h (X i) y ≤ M := (hTrial1 (X i)).2.1 y |>.2
        linarith
      refine ⟨by linarith, fun j hji => ?_⟩
      have hpair := hε_pair i j hji.symm
      have hd_pos : 0 < ‖X i - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hji (hInj he.symm))
      have hyj_gt : (2 / 3 : ℝ) * ‖X i - X j‖ < ‖y - X j‖ := by
        have htri : ‖X i - X j‖ ≤ ‖y - X i‖ + ‖y - X j‖ := by
          have := norm_sub_le (y - X j) (y - X i)
          rw [show (y - X j) - (y - X i) = X i - X j by abel] at this
          linarith
        linarith [hpair.1]
      have hyj_gt_eps : ε < ‖y - X j‖ := by linarith [hpair.1]
      have hyj_ne : y ≠ X j := fun h => by subst h; simp at hyj_gt_eps; linarith
      have hbj_eq : regularBranch h (X j) ε y = siteResidual h (X j) y := by
        unfold regularBranch shellPotential siteResidual coulombKernel
        rw [max_eq_right hyj_gt_eps.le, ite_eq_right hyj_ne, norm_sub_rev (X j) y]
      have hbj_le : siteResidual h (X j) y ≤ 3 / (2 * ‖X i - X j‖) := by
        unfold siteResidual coulombKernel
        rw [ite_eq_right hyj_ne, norm_sub_rev (X j) y]
        have h1 : ‖y - X j‖⁻¹ ≤ ((2 / 3 : ℝ) * ‖X i - X j‖)⁻¹ :=
          inv_anti₀ (by positivity) hyj_gt.le
        have h2 : ((2 / 3 : ℝ) * ‖X i - X j‖)⁻¹ = 3 / (2 * ‖X i - X j‖) := by
          field_simp [hd_pos.ne']
        linarith [(hTrial1 (X j)).2.1 y |>.1]
      have hinv_gt : 4 * M + 4 / ‖X i - X j‖ < ε⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) hε_pos]; exact hpair.2
      have h32_lt : 3 / (2 * ‖X i - X j‖) < ε⁻¹ - M := by
        have h4 : 3 / (2 * ‖X i - X j‖) < 4 / ‖X i - X j‖ := by
          rw [div_lt_div_iff₀ (by positivity) hd_pos]; nlinarith
        linarith
      exact ⟨hyj_gt_eps, by linarith [hbj_eq], by linarith⟩
    have hBallSub (i : Fin N) : Metric.closedBall (X i) ε ⊆ winnerCell h X i := by
      intro y hy
      by_cases hyx : y = X i
      · exact Or.inl hyx
      · obtain ⟨_, hbeat⟩ := hball_win i y hy
        have hy_le : ‖y - X i‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        have hres_ge : regularBranch h (X i) ε y ≤ siteResidual h (X i) y := by
          unfold regularBranch shellPotential siteResidual coulombKernel
          rw [max_eq_left hy_le, ite_eq_right hyx, norm_sub_rev (X i) y]
          have hpos : 0 < ‖y - X i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
          linarith [inv_anti₀ hpos hy_le]
        refine Or.inr ⟨fun j => ?_, fun j => ?_, fun j hji => ?_⟩
        · by_cases hji : j = i
          · subst hji; exact hyx
          · have hgt := (hbeat j hji).1
            intro he; subst he; simp at hgt; linarith
        · by_cases hji : j = i
          · subst hji; exact le_rfl
          · exact ((hbeat j hji).2.2.le).trans hres_ge
        · exact lt_of_lt_of_le (hbeat j (ne_of_lt hji)).2.2 hres_ge
    have hRegWinEq (i : Fin N) : regularWinner h X ε i = winnerCell h X i := by
      ext y
      by_cases hex : ∃ k : Fin N, y ∈ Metric.closedBall (X k) ε
      · obtain ⟨k, hyk⟩ := hex
        have hy_win_k : y ∈ winnerCell h X k := hBallSub k hyk
        have hy_reg_k : y ∈ regularWinner h X ε k := by
          refine ⟨fun j => ?_, fun j hjk => ?_⟩
          · by_cases hjk : j = k
            · subst hjk; exact le_rfl
            · exact ((hball_win k y hyk).2 j hjk).2.1.le
          · exact ((hball_win k y hyk).2 j (ne_of_lt hjk)).2.1
        by_cases hik : i = k
        · subst hik; exact ⟨fun _ => hy_win_k, fun _ => hy_reg_k⟩
        · have hnot_win : y ∉ winnerCell h X i :=
            fun hi => Set.disjoint_left.mp (hWinDisj hik) hi hy_win_k
          have hnot_reg : y ∉ regularWinner h X ε i := by
            intro hi
            have hle := hi.1 k
            have hlt := ((hball_win k y hyk).2 i hik).2.1
            linarith
          exact ⟨fun h => (hnot_reg h).elim, fun h => (hnot_win h).elim⟩
      · push Not at hex
        have hout (k : Fin N) : ε < ‖y - X k‖ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hex k
        have hne_all (k : Fin N) : y ≠ X k := fun h => by
          have := hout k; subst h; simp at this; linarith
        have hbr_eq (k : Fin N) : regularBranch h (X k) ε y = siteResidual h (X k) y := by
          unfold regularBranch shellPotential siteResidual coulombKernel
          rw [max_eq_right (hout k).le, ite_eq_right (hne_all k), norm_sub_rev (X k) y]
        simp only [regularWinner, winnerCell, mem_ofPred_eq, hbr_eq]
        exact ⟨fun h => Or.inr ⟨hne_all, h⟩, fun h => h.elim (fun he => (hne_all i he).elim) (fun h => h.2)⟩
    have hShell_int_trial (i : Fin N) : Integrable (siteTrial h (X i)) (shellMeasure (X i) ε) := by
      have := isProbabilityMeasure_shellMeasure (X i) ε
      refine (integrable_const M).mono' (hTrial1 (X i)).1.continuous.aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg ((hTrial1 (X i)).2.1 y).1]
      exact ((hTrial1 (X i)).2.1 y).2
    have hShell_int_potB (i : Fin N) : Integrable (raw.pot b₀) (shellMeasure (X i) ε) := by
      have := isProbabilityMeasure_shellMeasure (X i) ε
      refine (integrable_const C_potB).mono' hPotBCont.continuous.aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs]
      exact (hPotBDecay y).1.trans (div_le_self hCpotB_nn (by linarith [norm_nonneg y]))
    have hRegMaxNN (y : R3) : 0 ≤ regularMax h X ε y := by
      unfold regularMax
      rw [dite_eq_left hne]
      by_cases hex : ∃ k : Fin N, y ∈ Metric.closedBall (X k) ε
      · obtain ⟨k, hyk⟩ := hex
        exact ((hball_win k y hyk).1.le).trans
          (Finset.le_sup' (fun i => regularBranch h (X i) ε y) (Finset.mem_univ k))
      · push Not at hex
        let i0 : Fin N := ⟨0, hN⟩
        have hout : ε < ‖y - X i0‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hex i0
        have hne0 : y ≠ X i0 := fun h => by subst h; simp at hout; linarith
        have hbr : regularBranch h (X i0) ε y = siteResidual h (X i0) y := by
          unfold regularBranch shellPotential siteResidual coulombKernel
          rw [max_eq_right hout.le, ite_eq_right hne0, norm_sub_rev (X i0) y]
        exact (((hTrial1 (X i0)).2.2.1 y hne0).2.trans_eq hbr.symm).trans
          (Finset.le_sup' (fun i => regularBranch h (X i) ε y) (Finset.mem_univ i0))
    have hComplEq (i : Fin N) (y : R3) (hy : y ∈ (winnerCell h X i)ᶜ) :
        regularBranch h (X i) ε y = siteResidual h (X i) y ∧
        shellGradient (X i) ε y - ∇ (siteTrial h (X i)) y = siteResidualGradient h (X i) y := by
      have hnotBall : y ∉ Metric.closedBall (X i) ε := fun h => hy (hBallSub i h)
      have hgt : ε < ‖y - X i‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hnotBall
      have hne_xi : y ≠ X i := fun h => by subst h; simp at hgt; linarith
      constructor
      · unfold regularBranch shellPotential siteResidual coulombKernel
        rw [max_eq_right hgt.le, ite_eq_right hne_xi, norm_sub_rev (X i) y]
      · unfold shellGradient siteResidualGradient
        rw [ite_eq_left hgt, ite_eq_right hne_xi]
    -- `DecayingTest` for `regularField` and `regularMax`.
    have hShellDec (i : Fin N) : DecayingTest (shellPotential (X i) ε) (shellGradient (X i) ε) :=
      (l3.2.2.2.2.1 (X i) ε hε_pos).2.1
    have hRegFieldDec : DecayingTest (regularField h X ε) (regularFieldGradient h X ε) :=
      decayingTest_sub (decayingTest_finset_sum Finset.univ fun i _ => hShellDec i) hPotBDec
    have hBranchDec (i : Fin N) :
        DecayingTest (regularBranch h (X i) ε)
          (fun y => shellGradient (X i) ε y - ∇ (siteTrial h (X i)) y) :=
      decayingTest_sub (hShellDec i) (hSiteDec i)
    have hRegMaxGradMeas : Measurable (regularMaxGradient h X ε) := by
      unfold regularMaxGradient
      refine Finset.measurable_sum _ fun i _ => ?_
      have hsg : Measurable (shellGradient (X i) ε) := by
        unfold shellGradient
        refine Measurable.ite
          (measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable)
          (show Measurable ((fun p : R3 × R3 => coulombGradient p.1 p.2) ∘ fun y : R3 => (X i, y)) from
            measurable_coulombGradient.comp (measurable_const.prodMk measurable_id))
          measurable_const
      exact (hsg.sub (OneSided.S.gradient_continuous (hTrial1 (X i)).1).measurable).indicator (hWinMeas i)
    have hRegMaxGrad_on_cell (i : Fin N) (y : R3) (hy : y ∈ winnerCell h X i) :
        regularMaxGradient h X ε y = shellGradient (X i) ε y - ∇ (siteTrial h (X i)) y := by
      unfold regularMaxGradient
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hy _
      · intro j _ hji
        have hnot : y ∉ winnerCell h X j := fun hj => Set.disjoint_left.mp (hWinDisj hji) hj hy
        exact indicator_of_notMem hnot _
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hRegMax_on_cell (i : Fin N) (y : R3) (hy : y ∈ winnerCell h X i) :
        regularMax h X ε y = regularBranch h (X i) ε y := by
      unfold regularMax
      rw [dite_eq_left hne]
      have hyreg : y ∈ regularWinner h X ε i := (hRegWinEq i).symm ▸ hy
      apply le_antisymm
      · exact Finset.sup'_le hne _ fun j _ => hyreg.1 j
      · exact Finset.le_sup' (fun j => regularBranch h (X j) ε y) (Finset.mem_univ i)
    have hRegMaxDec : DecayingTest (regularMax h X ε) (regularMaxGradient h X ε) := by
      have hsup := l3.2.2.1 hN isOpen_univ
        (fun i => regularBranch h (X i) ε)
        (fun i y => shellGradient (X i) ε y - ∇ (siteTrial h (X i)) y)
        (fun i => ⟨(hBranchDec i).2.1, (hBranchDec i).2.2.1⟩)
      have hRegMaxEq : regularMax h X ε = fun y => Finset.univ.sup' hne (fun i => regularBranch h (X i) ε y) := by
        funext y; unfold regularMax; rw [dite_eq_left hne]
      have hattain : ∀ᵐ y ∂(Measure.restrict ν univ),
          ∃ i : Fin N, regularBranch h (X i) ε y = regularMax h X ε y ∧
            regularMaxGradient h X ε y = shellGradient (X i) ε y - ∇ (siteTrial h (X i)) y := by
        refine ae_of_all _ fun y => ?_
        have hyu : y ∈ ⋃ i : Fin N, winnerCell h X i := by rw [hWinCover]; trivial
        obtain ⟨i, hi⟩ := mem_iUnion.mp hyu
        exact ⟨i, (hRegMax_on_cell i y hi).symm, hRegMaxGrad_on_cell i y hi⟩
      have hweak_line := hsup.2.2.1 (regularMaxGradient h X ε) hRegMaxGradMeas.aestronglyMeasurable
        (by simpa only [hRegMaxEq] using hattain)
      have hcont : Continuous (regularMax h X ε) := by
        rw [hRegMaxEq]
        exact continuous_finset_sup' Finset.univ hne fun i _ => (hBranchDec i).1
      have hsq_dom : Integrable (fun y : R3 =>
          ∑ i : Fin N, ‖shellGradient (X i) ε y - ∇ (siteTrial h (X i)) y‖ ^ 2) ν :=
        integrable_finsetSum _ fun i _ => (hBranchDec i).2.2.2.2.1
      have hsq : Integrable (fun y : R3 => ‖regularMaxGradient h X ε y‖ ^ 2) ν := by
        refine hsq_dom.mono' (hRegMaxGradMeas.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hyu : y ∈ ⋃ i : Fin N, winnerCell h X i := by rw [hWinCover]; trivial
        obtain ⟨i, hi⟩ := mem_iUnion.mp hyu
        rw [hRegMaxGrad_on_cell i y hi]
        exact Finset.single_le_sum
          (f := fun j => ‖shellGradient (X j) ε y - ∇ (siteTrial h (X j)) y‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hmem : MemLp (regularMaxGradient h X ε) 2 ν :=
        (memLp_two_iff_integrable_sq_norm hRegMaxGradMeas.aestronglyMeasurable).mpr hsq
      have hdec : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : R3, |regularMax h X ε y| ≤ C / (1 + ‖y‖) := by
        choose C hC_nn hCd using fun i : Fin N => (hBranchDec i).2.2.2.2.2
        refine ⟨∑ i : Fin N, C i, Finset.sum_nonneg fun i _ => hC_nn i, fun y => ?_⟩
        have hyu : y ∈ ⋃ i : Fin N, winnerCell h X i := by rw [hWinCover]; trivial
        obtain ⟨i, hi⟩ := mem_iUnion.mp hyu
        rw [hRegMax_on_cell i y hi]
        calc
          |regularBranch h (X i) ε y| ≤ C i / (1 + ‖y‖) := hCd i y
          _ ≤ (∑ j : Fin N, C j) / (1 + ‖y‖) :=
              div_le_div_of_nonneg_right (Finset.single_le_sum (fun j _ => hC_nn j) (Finset.mem_univ i))
                (by positivity)
      exact ⟨hcont, hRegMaxEq ▸ hsup.1, hRegMaxEq ▸ hweak_line.1, hmem, hsq, hdec⟩
    have hbRegMaxInt : Integrable (fun y => b₀ y * regularMax h X ε y) ν := by
      obtain ⟨C, hC_nn, hCd⟩ := hRegMaxDec.2.2.2.2.2
      refine (hbInt.const_mul C).mono' (hbMeas.mul hRegMaxDec.1.measurable).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbCap y).1, mul_comm C]
      exact mul_le_mul_of_nonneg_left
        ((hCd y).trans (div_le_self hC_nn (by linarith [norm_nonneg y]))) (hbCap y).1
    -- Pointwise equality `regularFieldGradient - regularMaxGradient = remainderField`.
    have hDiffEqRem (y : R3) :
        regularFieldGradient h X ε y - regularMaxGradient h X ε y = remainderField h X y := by
      have hyu : y ∈ ⋃ i : Fin N, winnerCell h X i := by rw [hWinCover]; trivial
      obtain ⟨i, hi⟩ := mem_iUnion.mp hyu
      rw [hRegMaxGrad_on_cell i y hi]
      have hrem_i : remainderField h X y =
          (∑ j ∈ Finset.univ.erase i, coulombGradient (X j) y) +
            ∇ (siteTrial h (X i)) y - ∇ (raw.pot b₀) y := by
        unfold remainderField
        rw [Finset.sum_eq_single i]
        · exact indicator_of_mem hi _
        · intro j _ hji
          exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (hWinDisj hji) hj hi) _
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hrem_i]
      unfold regularFieldGradient
      have hsum_split : (∑ j : Fin N, shellGradient (X j) ε y) =
          shellGradient (X i) ε y + ∑ j ∈ Finset.univ.erase i, shellGradient (X j) ε y :=
        (Finset.add_sum_erase Finset.univ (fun j => shellGradient (X j) ε y) (Finset.mem_univ i)).symm
      have herase_eq : (∑ j ∈ Finset.univ.erase i, shellGradient (X j) ε y) =
          ∑ j ∈ Finset.univ.erase i, coulombGradient (X j) y := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hnotj : y ∉ winnerCell h X j := fun h => Set.disjoint_left.mp (hWinDisj hji) h hi
        have hnotBall : y ∉ Metric.closedBall (X j) ε := fun h => hnotj (hBallSub j h)
        have hgt : ε < ‖y - X j‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hnotBall
        unfold shellGradient
        rw [ite_eq_left hgt]
      rw [hsum_split, herase_eq]
      abel
    have hDiffInt : Integrates ν
        (fun y => ‖regularFieldGradient h X ε y - regularMaxGradient h X ε y‖ ^ 2)
        (6 * overlapRemainder h X) := by
      have hmem : MemLp (fun y => regularFieldGradient h X ε y - regularMaxGradient h X ε y) 2 ν :=
        hRegFieldDec.2.2.2.1.sub hRegMaxDec.2.2.2.1
      have hsq : Integrable (fun y => ‖regularFieldGradient h X ε y - regularMaxGradient h X ε y‖ ^ 2) ν :=
        (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
      refine ⟨hsq, ?_⟩
      unfold overlapRemainder
      rw [ite_eq_left hInj]
      simp_rw [hDiffEqRem]
      ring
    -- Line 1 of (5.2).
    have hLine1 : (1 / 6 : ℝ) * (∫ y, ‖regularFieldGradient h X ε y‖ ^ 2 ∂ν) - (N : ℝ) / (2 * ε) =
        pairSum X - (∑ i : Fin N, ∫ y, raw.pot b₀ y ∂shellMeasure (X i) ε) + raw.energy b₀ := by
      have hSmem (i : Fin N) : MemLp (shellGradient (X i) ε) 2 ν := (hShellDec i).2.2.2.1
      have hSumMem : MemLp (fun y => ∑ i : Fin N, shellGradient (X i) ε y) 2 ν :=
        memLp_finsetSum _ fun i _ => hSmem i
      have hSumSqInt : Integrable (fun y => ‖∑ i : Fin N, shellGradient (X i) ε y‖ ^ 2) ν :=
        (memLp_two_iff_integrable_sq_norm hSumMem.aestronglyMeasurable).mp hSumMem
      have hCrossInt : Integrable (fun y => inner ℝ (∑ i : Fin N, shellGradient (X i) ε y) (∇ (raw.pot b₀) y)) ν :=
        memLp_two_integrable_inner hSumMem hGradPotBMemLp
      have hexp (y : R3) : ‖regularFieldGradient h X ε y‖ ^ 2 =
          ‖∑ i : Fin N, shellGradient (X i) ε y‖ ^ 2 -
            2 * inner ℝ (∑ i : Fin N, shellGradient (X i) ε y) (∇ (raw.pot b₀) y) +
            ‖∇ (raw.pot b₀) y‖ ^ 2 := by
        unfold regularFieldGradient
        exact norm_sub_sq_real _ _
      have hInt_exp : (∫ y, ‖regularFieldGradient h X ε y‖ ^ 2 ∂ν) =
          (∫ y, ‖∑ i : Fin N, shellGradient (X i) ε y‖ ^ 2 ∂ν) -
            2 * (∫ y, inner ℝ (∑ i : Fin N, shellGradient (X i) ε y) (∇ (raw.pot b₀) y) ∂ν) +
            (∫ y, ‖∇ (raw.pot b₀) y‖ ^ 2 ∂ν) := by
        simp_rw [hexp]
        have hSub : Integrable (fun y => ‖∑ i : Fin N, shellGradient (X i) ε y‖ ^ 2 -
            2 * inner ℝ (∑ i : Fin N, shellGradient (X i) ε y) (∇ (raw.pot b₀) y)) ν :=
          hSumSqInt.sub (hCrossInt.const_mul 2)
        rw [integral_add hSub hGradPotBSq,
          integral_sub hSumSqInt (hCrossInt.const_mul 2), integral_const_mul]
      have hInt_sumSq : (∫ y, ‖∑ i : Fin N, shellGradient (X i) ε y‖ ^ 2 ∂ν) =
          (N : ℝ) * (3 / ε) + 6 * pairSum X := by
        have hpt (y : R3) : ‖∑ i : Fin N, shellGradient (X i) ε y‖ ^ 2 =
            ∑ i : Fin N, (‖shellGradient (X i) ε y‖ ^ 2 +
              ∑ j ∈ Finset.univ.erase i, inner ℝ (shellGradient (X i) ε y) (shellGradient (X j) ε y)) := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq]
        simp_rw [hpt]
        have hterm_int (i : Fin N) : Integrable (fun y => ‖shellGradient (X i) ε y‖ ^ 2 +
            ∑ j ∈ Finset.univ.erase i, inner ℝ (shellGradient (X i) ε y) (shellGradient (X j) ε y)) ν :=
          ((hShellDec i).2.2.2.2.1).add
            (integrable_finsetSum _ fun j _ => memLp_two_integrable_inner (hSmem i) (hSmem j))
        rw [integral_finsetSum _ fun i _ => hterm_int i]
        have hterm (i : Fin N) :
            (∫ y, (‖shellGradient (X i) ε y‖ ^ 2 +
              ∑ j ∈ Finset.univ.erase i, inner ℝ (shellGradient (X i) ε y) (shellGradient (X j) ε y)) ∂ν) =
            3 / ε + ∑ j ∈ Finset.univ.erase i, 3 * coulombKernel (X i) (X j) := by
          rw [integral_add (hShellDec i).2.2.2.2.1
              (integrable_finsetSum _ fun j _ => memLp_two_integrable_inner (hSmem i) (hSmem j)),
            (l3.2.2.2.2.1 (X i) ε hε_pos).2.2.1.2,
            integral_finsetSum _ fun j _ => memLp_two_integrable_inner (hSmem i) (hSmem j)]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hpair_ij := ((l3.2.2.2.2.1 (X i) ε hε_pos).2.2.2 _ _ (hShellDec j)).2.2
          have h2eps : 2 * ε < ‖X i - X j‖ := by linarith [(hε_pair i j hji.symm).1, hε_pos]
          have hnewt := (l3.2.2.2.2.2.1 (X i) (X j) ε hε_pos h2eps).2
          rw [hpair_ij, hnewt]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, sum_erase_coulombKernel_eq_two_mul_pairSum X]
        ring
      have hInt_cross : (∫ y, inner ℝ (∑ i : Fin N, shellGradient (X i) ε y) (∇ (raw.pot b₀) y) ∂ν) =
          3 * ∑ i : Fin N, ∫ y, raw.pot b₀ y ∂shellMeasure (X i) ε := by
        simp_rw [sum_inner]
        rw [integral_finsetSum _ fun i _ => memLp_two_integrable_inner (hSmem i) hGradPotBMemLp,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact ((l3.2.2.2.2.1 (X i) ε hε_pos).2.2.2 _ _ hPotBDec).2.2
      rw [hInt_exp, hInt_sumSq, hInt_cross, hEnergyB]
      ring
    -- Line 2 of (5.2).
    let s := fun i : Fin N => ∫ y, siteTrial h (X i) y ∂shellMeasure (X i) ε
    have hLine2 : Integrates ν
        (fun y => inner ℝ (regularFieldGradient h X ε y) (regularMaxGradient h X ε y))
        (3 * ((N : ℝ) / ε - (∑ i : Fin N, s i) - ∫ y, b₀ y * regularMax h X ε y ∂ν)) := by
      have hint := memLp_two_integrable_inner hRegFieldDec.2.2.2.1 hRegMaxDec.2.2.2.1
      refine ⟨hint, ?_⟩
      have hSmem (i : Fin N) : MemLp (shellGradient (X i) ε) 2 ν := (hShellDec i).2.2.2.1
      have hSumMem : MemLp (fun y => ∑ i : Fin N, shellGradient (X i) ε y) 2 ν :=
        memLp_finsetSum _ fun i _ => hSmem i
      have hrew (y : R3) : inner ℝ (regularFieldGradient h X ε y) (regularMaxGradient h X ε y) =
          (∑ i : Fin N, inner ℝ (shellGradient (X i) ε y) (regularMaxGradient h X ε y)) -
            inner ℝ (∇ (raw.pot b₀) y) (regularMaxGradient h X ε y) := by
        unfold regularFieldGradient
        rw [inner_sub_left, sum_inner]
      simp_rw [hrew]
      rw [integral_sub (integrable_finsetSum _ fun i _ => memLp_two_integrable_inner (hSmem i) hRegMaxDec.2.2.2.1)
          (memLp_two_integrable_inner hGradPotBMemLp hRegMaxDec.2.2.2.1),
        integral_finsetSum _ fun i _ => memLp_two_integrable_inner (hSmem i) hRegMaxDec.2.2.2.1]
      have hShellTerm (i : Fin N) :
          (∫ y, inner ℝ (shellGradient (X i) ε y) (regularMaxGradient h X ε y) ∂ν) =
            3 * (ε⁻¹ - s i) := by
        have hp := ((l3.2.2.2.2.1 (X i) ε hε_pos).2.2.2 _ _ hRegMaxDec).2.2
        rw [hp]
        congr 1
        have := isProbabilityMeasure_shellMeasure (X i) ε
        have hmap_max : (∫ y, regularMax h X ε y ∂shellMeasure (X i) ε) =
            ∫ ω : Metric.sphere (0 : R3) 1, regularMax h X ε (X i + ε • (ω : R3)) ∂unitSphereMeasure := by
          unfold shellMeasure
          exact integral_map
            (by fun_prop : Continuous (fun ω : Metric.sphere (0 : R3) 1 => X i + ε • (ω : R3))).measurable.aemeasurable
            hRegMaxDec.1.aestronglyMeasurable
        have hmap_site : s i =
            ∫ ω : Metric.sphere (0 : R3) 1, siteTrial h (X i) (X i + ε • (ω : R3)) ∂unitSphereMeasure := by
          dsimp only [s]; unfold shellMeasure
          exact integral_map
            (by fun_prop : Continuous (fun ω : Metric.sphere (0 : R3) 1 => X i + ε • (ω : R3))).measurable.aemeasurable
            (hTrial1 (X i)).1.continuous.aestronglyMeasurable
        have hpt (ω : Metric.sphere (0 : R3) 1) :
            regularMax h X ε (X i + ε • (ω : R3)) = ε⁻¹ - siteTrial h (X i) (X i + ε • (ω : R3)) := by
          have hmem : X i + ε • (ω : R3) ∈ Metric.closedBall (X i) ε := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg hε_pos.le, norm_eq_of_mem_sphere ω, mul_one]
          rw [hRegMax_on_cell i _ (hBallSub i hmem)]
          unfold regularBranch shellPotential
          have hnorm : ‖(X i + ε • (ω : R3)) - X i‖ = ε := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le,
              norm_eq_of_mem_sphere ω, mul_one]
          rw [hnorm, max_self]
        rw [hmap_max, hmap_site]
        simp_rw [hpt]
        have hsite_int_ω : Integrable (fun ω : Metric.sphere (0 : R3) 1 =>
            siteTrial h (X i) (X i + ε • (ω : R3))) unitSphereMeasure :=
          ((hTrial1 (X i)).1.continuous.comp
            (by fun_prop)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_sub (integrable_const ε⁻¹) hsite_int_ω, integral_const, probReal_univ, one_smul]
      have hPotBTerm : (∫ y, inner ℝ (∇ (raw.pot b₀) y) (regularMaxGradient h X ε y) ∂ν) =
          3 * ∫ y, b₀ y * regularMax h X ε y ∂ν := by
        have hp := (l3.2.2.2.1 μb (∇ (raw.pot b₀)) hGradPotBMemLp hμb_compact
          (regularMax h X ε) (regularMaxGradient h X ε) hRegMaxDec).2.2.2
        rw [hp]
        dsimp only [μb]
        rw [integral_zero_measure, sub_zero,
          integral_withDensity_eq_integral_toReal_smul hbMeas.ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [ENNReal.toReal_ofReal (hbCap y).1, smul_eq_mul]
        rfl
      simp_rw [hShellTerm]
      rw [hPotBTerm, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    -- Line 3 of (5.2).
    have hLine3 : (1 / 6 : ℝ) * (∫ y, ‖regularMaxGradient h X ε y‖ ^ 2 ∂ν) =
        (N : ℝ) / (2 * ε) - (∑ i : Fin N, s i) +
          (1 / 6 : ℝ) * (∑ i : Fin N, ∫ y, ‖∇ (siteTrial h (X i)) y‖ ^ 2 ∂ν) -
          (1 / 6 : ℝ) * (∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ,
            ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν) := by
      have hpt (y : R3) : ‖regularMaxGradient h X ε y‖ ^ 2 =
          ∑ i : Fin N, (winnerCell h X i).indicator
            (fun z => ‖shellGradient (X i) ε z - ∇ (siteTrial h (X i)) z‖ ^ 2) y := by
        have hyu : y ∈ ⋃ i : Fin N, winnerCell h X i := by rw [hWinCover]; trivial
        obtain ⟨i, hi⟩ := mem_iUnion.mp hyu
        rw [hRegMaxGrad_on_cell i y hi, Finset.sum_eq_single i]
        · exact (indicator_of_mem hi
            (fun z => ‖shellGradient (X i) ε z - ∇ (siteTrial h (X i)) z‖ ^ 2)).symm
        · intro j _ hji
          exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (hWinDisj hji) hj hi) _
        · intro h; exact (h (Finset.mem_univ i)).elim
      simp_rw [hpt]
      rw [integral_finsetSum _ fun i _ =>
        ((hBranchDec i).2.2.2.2.1).indicator (hWinMeas i)]
      have hterm (i : Fin N) :
          (∫ y, (winnerCell h X i).indicator
              (fun z => ‖shellGradient (X i) ε z - ∇ (siteTrial h (X i)) z‖ ^ 2) y ∂ν) =
            3 / ε - 6 * s i + (∫ y, ‖∇ (siteTrial h (X i)) y‖ ^ 2 ∂ν) -
              ∫ y in (winnerCell h X i)ᶜ, ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν := by
        rw [integral_indicator (hWinMeas i)]
        have hfull_int : Integrable (fun z => ‖shellGradient (X i) ε z - ∇ (siteTrial h (X i)) z‖ ^ 2) ν :=
          (hBranchDec i).2.2.2.2.1
        have hsplit := integral_add_compl (hWinMeas i) hfull_int
        have hcompl_eq :
            (∫ y in (winnerCell h X i)ᶜ, ‖shellGradient (X i) ε y - ∇ (siteTrial h (X i)) y‖ ^ 2 ∂ν) =
              ∫ y in (winnerCell h X i)ᶜ, ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν := by
          refine setIntegral_congr_fun (hWinMeas i).compl fun y hy => ?_
          rw [(hComplEq i y hy).2]
        have hfull_val :
            (∫ y, ‖shellGradient (X i) ε y - ∇ (siteTrial h (X i)) y‖ ^ 2 ∂ν) =
              3 / ε - 6 * s i + ∫ y, ‖∇ (siteTrial h (X i)) y‖ ^ 2 ∂ν := by
          have hexp (y : R3) : ‖shellGradient (X i) ε y - ∇ (siteTrial h (X i)) y‖ ^ 2 =
              ‖shellGradient (X i) ε y‖ ^ 2 -
                2 * inner ℝ (shellGradient (X i) ε y) (∇ (siteTrial h (X i)) y) +
                ‖∇ (siteTrial h (X i)) y‖ ^ 2 := norm_sub_sq_real _ _
          simp_rw [hexp]
          have h1 := (l3.2.2.2.2.1 (X i) ε hε_pos).2.2.1
          have h2 := ((l3.2.2.2.2.1 (X i) ε hε_pos).2.2.2 _ _ (hSiteDec i)).2
          have h3 := (hTrial1 (X i)).2.2.2.2.2.1
          have hSub : Integrable (fun y => ‖shellGradient (X i) ε y‖ ^ 2 -
              2 * inner ℝ (shellGradient (X i) ε y) (∇ (siteTrial h (X i)) y)) ν :=
            h1.1.sub (h2.1.const_mul 2)
          rw [integral_add hSub h3,
            integral_sub h1.1 (h2.1.const_mul 2), integral_const_mul, h1.2, h2.2]
          dsimp only [s]; ring
        linarith
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    exact ⟨fun i => ⟨hBallSub i, hRegWinEq i, hShell_int_trial i, hShell_int_potB i⟩,
      hRegMaxNN, hComplEq, hRegFieldDec, hRegMaxDec, hbRegMaxInt, hDiffInt,
      hLine1, hLine2, hLine3⟩
  -- 3. Existence of small shell radii (`∀ᶠ ε in 𝓝[>] 0, SmallShells cap X ε`).
  have hev_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SmallShells cap X ε := by
    by_cases hN1 : N = 1
    · have hpos : (0 : ℝ) < (4 * M + 1)⁻¹ := by positivity
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with ε hε0 hε1
      refine ⟨hε0, fun _ => hε1, fun i j hij => ?_⟩
      have : i = j := Fin.ext (by omega)
      exact (hij this).elim
    · let pairs : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 ≠ p.2)
      have hp_ne : pairs.Nonempty := by
        have hN2 : 2 ≤ N := by omega
        refine ⟨(⟨0, hN⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro h; simp at h
      let bound : Fin N × Fin N → ℝ := fun p => min (‖X p.1 - X p.2‖ / 3) (4 * M + 4 / ‖X p.1 - X p.2‖)⁻¹
      let ε₀ : ℝ := pairs.inf' hp_ne bound
      have hε₀_pos : 0 < ε₀ := by
        rw [Finset.lt_inf'_iff hp_ne]
        intro p hp
        have hne_p : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        have hd : 0 < ‖X p.1 - X p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hne_p (hInj he))
        exact lt_min (by positivity) (by positivity)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε₀_pos)] with ε hε0 hε1
      refine ⟨hε0, fun h => (hN1 h).elim, fun i j hij => ?_⟩
      have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hle : ε₀ ≤ bound (i, j) := Finset.inf'_le bound hmem
      have hlt : ε < bound (i, j) := lt_of_lt_of_le hε1 hle
      exact ⟨lt_of_lt_of_le hlt (min_le_left _ _), lt_of_lt_of_le hlt (min_le_right _ _)⟩
  obtain ⟨ε₀, hε₀⟩ := hev_small.exists
  have hReg0 := hReg ε₀ hε₀
  -- 4. Unregularized integrability and nonnegativity.
  have hResInt (i : Fin N) : Integrable (fun y => b₀ y * siteResidual h (X i) y) ν := by
    have hdom : Integrable (fun y => b₀ y * ‖X i - y‖⁻¹) ν := C0.Z.raw_pot_integrable hbAdm (X i)
    have hmeas : Measurable (fun y => b₀ y * siteResidual h (X i) y) :=
      hbMeas.mul (show Measurable ((fun p : R3 × R3 => siteResidual h p.1 p.2) ∘ fun y : R3 => (X i, y)) from
        hResMeas.comp (measurable_const.prodMk measurable_id))
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    by_cases hy : y = X i
    · subst hy; simp [siteResidual]
    · have hst := (hTrial1 (X i)).2.1 y
      have hle := (hTrial1 (X i)).2.2.1 y hy
      rw [Real.norm_of_nonneg (mul_nonneg (hbCap y).1 hle.2)]
      unfold siteResidual coulombKernel
      rw [ite_eq_right hy]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hst.1) (hbCap y).1
  have hGradComplInt (i : Fin N) :
      Integrable (fun y => ‖siteResidualGradient h (X i) y‖ ^ 2)
        (Measure.restrict ν (winnerCell h X i)ᶜ) := by
    have hbr_sq : Integrable (fun y => ‖shellGradient (X i) ε₀ y - ∇ (siteTrial h (X i)) y‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm
        (((l3.2.2.2.2.1 (X i) ε₀ hε₀.1).2.1.2.2.2.1).sub (hTrial1 (X i)).2.2.2.2.1).aestronglyMeasurable).mp
        (((l3.2.2.2.2.1 (X i) ε₀ hε₀.1).2.1.2.2.2.1).sub (hTrial1 (X i)).2.2.2.2.1)
    exact hbr_sq.integrableOn.congr_fun (fun y hy => by dsimp only; rw [(hReg0.2.2.1 i y hy).2]) (hWinMeas i).compl
  have hLosingInt (i : Fin N) :
      Integrable (losingDensity h X i) (Measure.restrict ν (winnerCell h X i)ᶜ) :=
    (hResInt i).integrableOn.add ((hGradComplInt i).const_mul (1 / 6))
  have hRemSqInt : Integrable (fun y => ‖remainderField h X y‖ ^ 2) ν := by
    have hdiff := hReg0.2.2.2.2.2.2.1.1
    refine hdiff.congr (ae_of_all _ fun y => ?_)
    have hyu : y ∈ ⋃ i : Fin N, winnerCell h X i := by rw [hWinCover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hyu
    have h1 : regularMaxGradient h X ε₀ y = shellGradient (X i) ε₀ y - ∇ (siteTrial h (X i)) y := by
      unfold regularMaxGradient
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hi _
      · intro j _ hji
        exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (hWinDisj hji) hj hi) _
      · intro h; exact (h (Finset.mem_univ i)).elim
    have h2 : remainderField h X y =
        (∑ j ∈ Finset.univ.erase i, coulombGradient (X j) y) +
          ∇ (siteTrial h (X i)) y - ∇ (raw.pot b₀) y := by
      unfold remainderField
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hi _
      · intro j _ hji
        exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (hWinDisj hji) hj hi) _
      · intro h; exact (h (Finset.mem_univ i)).elim
    have h3 : regularFieldGradient h X ε₀ y - regularMaxGradient h X ε₀ y = remainderField h X y := by
      rw [h1, h2]
      unfold regularFieldGradient
      have hsum_split : (∑ j : Fin N, shellGradient (X j) ε₀ y) =
          shellGradient (X i) ε₀ y + ∑ j ∈ Finset.univ.erase i, shellGradient (X j) ε₀ y :=
        (Finset.add_sum_erase Finset.univ (fun j => shellGradient (X j) ε₀ y) (Finset.mem_univ i)).symm
      have herase_eq : (∑ j ∈ Finset.univ.erase i, shellGradient (X j) ε₀ y) =
          ∑ j ∈ Finset.univ.erase i, coulombGradient (X j) y := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hnotj : y ∉ winnerCell h X j := fun h => Set.disjoint_left.mp (hWinDisj hji) h hi
        have hnotBall : y ∉ Metric.closedBall (X j) ε₀ := fun h => hnotj ((hReg0.1 j).1 h)
        have hgt : ε₀ < ‖y - X j‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hnotBall
        unfold shellGradient; rw [ite_eq_left hgt]
      rw [hsum_split, herase_eq]; abel
    dsimp only; rw [h3]
  have hLossNN : 0 ≤ overlapLoss h X := by
    unfold overlapLoss
    rw [ite_eq_left hInj]
    refine Finset.sum_nonneg fun i _ => integral_nonneg fun y => add_nonneg ?_ (by positivity)
    refine mul_nonneg (hbCap y).1 ?_
    by_cases hy : y = X i
    · simp [siteResidual, hy]
    · exact ((hTrial1 (X i)).2.2.1 y hy).2
  have hRemNN : 0 ≤ overlapRemainder h X := by
    unfold overlapRemainder
    rw [ite_eq_left hInj]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  have hGradLeLoss :
      (1 / 6 : ℝ) * (∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ,
        ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν) ≤ overlapLoss h X := by
    unfold overlapLoss
    rw [ite_eq_left hInj, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold losingDensity
    rw [integral_add (hResInt i).integrableOn ((hGradComplInt i).const_mul (1 / 6)),
      integral_const_mul]
    have hnn : 0 ≤ ∫ y in (winnerCell h X i)ᶜ, b₀ y * siteResidual h (X i) y ∂ν := by
      refine integral_nonneg fun y => mul_nonneg (hbCap y).1 ?_
      by_cases hy : y = X i
      · simp [siteResidual, hy]
      · exact ((hTrial1 (X i)).2.2.1 y hy).2
    linarith
  -- 5. Pass `ε ↓ 0` in the exact cancellation of (5.2) to prove (5.1).
  have hCancel_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      pairSum X - (∑ i : Fin N, ∫ y, raw.pot b₀ y ∂shellMeasure (X i) ε) + raw.energy b₀ =
        -(1 / 6 : ℝ) * (∑ i : Fin N, ∫ y, ‖∇ (siteTrial h (X i)) y‖ ^ 2 ∂ν) -
          (∫ y, b₀ y * regularMax h X ε y ∂ν) +
          (1 / 6 : ℝ) * (∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ,
            ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν) +
          overlapRemainder h X := by
    filter_upwards [hev_small] with ε hε
    obtain ⟨_, _, _, hFieldDec, hMaxDec, _, hDiff, hL1, hL2, hL3⟩ := hReg ε hε
    have hexp (y : R3) : ‖regularFieldGradient h X ε y - regularMaxGradient h X ε y‖ ^ 2 =
        ‖regularFieldGradient h X ε y‖ ^ 2 -
          2 * inner ℝ (regularFieldGradient h X ε y) (regularMaxGradient h X ε y) +
          ‖regularMaxGradient h X ε y‖ ^ 2 := norm_sub_sq_real _ _
    have hInt_diff : 6 * overlapRemainder h X =
        (∫ y, ‖regularFieldGradient h X ε y‖ ^ 2 ∂ν) -
          2 * (∫ y, inner ℝ (regularFieldGradient h X ε y) (regularMaxGradient h X ε y) ∂ν) +
          (∫ y, ‖regularMaxGradient h X ε y‖ ^ 2 ∂ν) := by
      rw [← hDiff.2]
      simp_rw [hexp]
      have hSub : Integrable (fun y => ‖regularFieldGradient h X ε y‖ ^ 2 -
          2 * inner ℝ (regularFieldGradient h X ε y) (regularMaxGradient h X ε y)) ν :=
        hFieldDec.2.2.2.2.1.sub (hL2.1.const_mul 2)
      rw [integral_add hSub hMaxDec.2.2.2.2.1,
        integral_sub hFieldDec.2.2.2.2.1 (hL2.1.const_mul 2), integral_const_mul]
    have hNeps : (N : ℝ) / (2 * ε) = (1 / 2 : ℝ) * ((N : ℝ) / ε) := by
      field_simp [hε.1.ne']
    linarith [hInt_diff, hL1, hL2.2, hL3, hNeps]
  have hLHS_lim : Tendsto
      (fun ε => pairSum X - (∑ i : Fin N, ∫ y, raw.pot b₀ y ∂shellMeasure (X i) ε) + raw.energy b₀)
      (𝓝[>] 0) (𝓝 (fieldEnergy h X)) := by
    unfold fieldEnergy
    refine (tendsto_const_nhds.sub ?_).add tendsto_const_nhds
    exact tendsto_finsetSum Finset.univ fun i _ => l3.2.2.2.2.2.2 (raw.pot b₀) hPotBCont.continuous (X i)
  have hMax_lim : Tendsto (fun ε => ∫ y, b₀ y * regularMax h X ε y ∂ν) (𝓝[>] 0)
      (𝓝 ((∑ i : Fin N, ∫ y, b₀ y * siteResidual h (X i) y ∂ν) -
        ∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ, b₀ y * siteResidual h (X i) y ∂ν)) := by
    let F_lim : R3 → ℝ := fun y =>
      (∑ i : Fin N, b₀ y * siteResidual h (X i) y) -
        ∑ i : Fin N, (winnerCell h X i)ᶜ.indicator (fun z => b₀ z * siteResidual h (X i) z) y
    have hF_lim_eq : (∫ y, F_lim y ∂ν) =
        (∑ i : Fin N, ∫ y, b₀ y * siteResidual h (X i) y ∂ν) -
          ∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ, b₀ y * siteResidual h (X i) y ∂ν := by
      dsimp only [F_lim]
      rw [integral_sub (integrable_finsetSum _ fun i _ => hResInt i)
          (integrable_finsetSum _ fun i _ => (hResInt i).indicator (hWinMeas i).compl),
        integral_finsetSum _ fun i _ => hResInt i,
        integral_finsetSum _ fun i _ => (hResInt i).indicator (hWinMeas i).compl]
      congr 1
      exact Finset.sum_congr rfl fun i _ => integral_indicator (hWinMeas i).compl
    rw [← hF_lim_eq]
    let dom : R3 → ℝ := fun y => ∑ i : Fin N, b₀ y * ‖X i - y‖⁻¹
    have hdom_int : Integrable dom ν :=
      integrable_finsetSum _ fun i _ => C0.Z.raw_pot_integrable hbAdm (X i)
    have hne_sites : ∀ᵐ y ∂ν, ∀ i : Fin N, y ≠ X i := by
      rw [ae_all_iff]
      intro i
      rw [ae_iff, Units.space, smul_apply, smul_eq_mul, mul_eq_zero,
        or_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos c_pos 3))]
      simp [measure_singleton]
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards [hev_small] with ε hε
      exact (hReg ε hε).2.2.2.2.2.1.aestronglyMeasurable
    · filter_upwards [hev_small] with ε hε
      filter_upwards [hne_sites] with y hy
      have hnn := (hReg ε hε).2.1 y
      rw [Real.norm_of_nonneg (mul_nonneg (hbCap y).1 hnn)]
      have hle_sum : regularMax h X ε y ≤ ∑ i : Fin N, ‖X i - y‖⁻¹ := by
        unfold regularMax
        rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ fun i _ => ?_
        have hbr : regularBranch h (X i) ε y ≤ ‖X i - y‖⁻¹ := by
          unfold regularBranch shellPotential
          have hpos : 0 < ‖y - X i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy i))
          have h1 : (max ε ‖y - X i‖)⁻¹ ≤ ‖y - X i‖⁻¹ := inv_anti₀ hpos (le_max_right _ _)
          have hrev : ‖y - X i‖ = ‖X i - y‖ := norm_sub_rev y (X i)
          rw [hrev] at h1 ⊢
          linarith [(hTrial1 (X i)).2.1 y |>.1]
        exact hbr.trans (Finset.single_le_sum (f := fun j => ‖X j - y‖⁻¹)
          (fun j _ => inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_univ i))
      calc
        b₀ y * regularMax h X ε y ≤ b₀ y * ∑ i : Fin N, ‖X i - y‖⁻¹ :=
          mul_le_mul_of_nonneg_left hle_sum (hbCap y).1
        _ = dom y := by dsimp only [dom]; rw [Finset.mul_sum]
    · filter_upwards [hne_sites] with y hy
      have hyu : y ∈ ⋃ i : Fin N, winnerCell h X i := by rw [hWinCover]; trivial
      obtain ⟨i, hi⟩ := mem_iUnion.mp hyu
      have hF_pt : F_lim y = b₀ y * siteResidual h (X i) y := by
        dsimp only [F_lim]
        have hsum_compl :
            (∑ j : Fin N, (winnerCell h X j)ᶜ.indicator (fun z => b₀ z * siteResidual h (X j) z) y) =
              ∑ j ∈ Finset.univ.erase i, b₀ y * siteResidual h (X j) y := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            indicator_of_notMem (show y ∉ (winnerCell h X i)ᶜ from not_not.mpr hi), zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          exact indicator_of_mem (show y ∈ (winnerCell h X j)ᶜ from
            fun h => Set.disjoint_left.mp (hWinDisj hji) h hi) _
        rw [hsum_compl, ← Finset.add_sum_erase _ (fun j => b₀ y * siteResidual h (X j) y) (Finset.mem_univ i)]
        ring
      rw [hF_pt]
      refine tendsto_const_nhds.congr' ?_
      let d_y : ℝ := Finset.univ.inf' hne (fun j : Fin N => ‖y - X j‖)
      have hdy_pos : 0 < d_y := (Finset.lt_inf'_iff hne).mpr fun j _ =>
        norm_pos_iff.mpr (sub_ne_zero.mpr (hy j))
      filter_upwards [hev_small, nhdsWithin_le_nhds (Iio_mem_nhds hdy_pos)] with ε hε hε_lt
      have hgt (j : Fin N) : ε < ‖y - X j‖ :=
        lt_of_lt_of_le hε_lt (Finset.inf'_le (fun k : Fin N => ‖y - X k‖) (Finset.mem_univ j))
      have hbr_eq (j : Fin N) : regularBranch h (X j) ε y = siteResidual h (X j) y := by
        unfold regularBranch shellPotential siteResidual coulombKernel
        rw [max_eq_right (hgt j).le, ite_eq_right (hy j), norm_sub_rev (X j) y]
      have hy_reg : y ∈ regularWinner h X ε i := ((hReg ε hε).1 i).2.1.symm ▸ hi
      have hmax_eq : regularMax h X ε y = regularBranch h (X i) ε y := by
        unfold regularMax
        rw [dite_eq_left hne]
        exact le_antisymm (Finset.sup'_le hne _ fun j _ => hy_reg.1 j)
          (Finset.le_sup' (fun j => regularBranch h (X j) ε y) (Finset.mem_univ i))
      rw [hmax_eq, hbr_eq i]
  have hRHS_lim : Tendsto
      (fun ε => -(1 / 6 : ℝ) * (∑ i : Fin N, ∫ y, ‖∇ (siteTrial h (X i)) y‖ ^ 2 ∂ν) -
        (∫ y, b₀ y * regularMax h X ε y ∂ν) +
        (1 / 6 : ℝ) * (∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ,
          ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν) +
        overlapRemainder h X)
      (𝓝[>] 0)
      (𝓝 (-(1 / 6 : ℝ) * (∑ i : Fin N, ∫ y, ‖∇ (siteTrial h (X i)) y‖ ^ 2 ∂ν) -
        ((∑ i : Fin N, ∫ y, b₀ y * siteResidual h (X i) y ∂ν) -
          ∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ, b₀ y * siteResidual h (X i) y ∂ν) +
        (1 / 6 : ℝ) * (∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ,
          ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν) +
        overlapRemainder h X)) :=
    ((tendsto_const_nhds.sub hMax_lim).add tendsto_const_nhds).add tendsto_const_nhds
  have hMain : fieldEnergy h X =
      -(∑ i : Fin N, siteCost h (X i)) + overlapLoss h X + overlapRemainder h X := by
    have heq := tendsto_nhds_unique (hLHS_lim.congr' hCancel_eps) hRHS_lim
    have hSiteSum : (∑ i : Fin N, siteCost h (X i)) =
        (1 / 6 : ℝ) * (∑ i : Fin N, ∫ y, ‖∇ (siteTrial h (X i)) y‖ ^ 2 ∂ν) +
          ∑ i : Fin N, ∫ y, b₀ y * siteResidual h (X i) y ∂ν := by
      unfold siteCost
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hLossExpand : overlapLoss h X =
        (∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ, b₀ y * siteResidual h (X i) y ∂ν) +
          (1 / 6 : ℝ) * (∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ,
            ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν) := by
      unfold overlapLoss
      rw [ite_eq_left hInj]
      have hterm (i : Fin N) :
          (∫ y in (winnerCell h X i)ᶜ, losingDensity h X i y ∂ν) =
            (∫ y in (winnerCell h X i)ᶜ, b₀ y * siteResidual h (X i) y ∂ν) +
              (1 / 6 : ℝ) * ∫ y in (winnerCell h X i)ᶜ, ‖siteResidualGradient h (X i) y‖ ^ 2 ∂ν := by
        unfold losingDensity
        rw [integral_add (hResInt i).integrableOn ((hGradComplInt i).const_mul (1 / 6)),
          integral_const_mul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [heq, hSiteSum, hLossExpand]
  exact ⟨fun i => ⟨hWinMeas i, hWinSelf i⟩, hWinDisj, hWinCover, hReg,
    fun i => ⟨hResInt i, hLosingInt i, (hResInt i).integrableOn, hGradComplInt i⟩,
    hRemSqInt, hLossNN, hRemNN, hGradLeLoss, hMain⟩

end

end LiebOxford.Blueprint.T2.B
