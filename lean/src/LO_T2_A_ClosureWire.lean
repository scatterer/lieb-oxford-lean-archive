import LO_T2_Statement

/-!
# R1 wiring for the N-body closure (`T2L0Statement`)

Derives `T2L0Statement` directly from the hand-off propositions `T2L0aStatement`,
`T2L0cStatement`, and `T2L0dStatement`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open LiebOxford.Blueprint.C0
open LiebOxford.Blueprint.C0.Units (raw)

namespace LiebOxford.Blueprint.T2.A

noncomputable section

/-- Lemma 0 derived from the hand-off propositions 0a, 0c, and 0d. -/
theorem closure_of (h0a : T2L0aStatement) (h0c : T2L0cStatement) (h0d : T2L0dStatement) :
    T2L0Statement := by
  intro a hs N ρ P hState
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨_, _, hpow0, hind0⟩ := h0a.2.2.2 hState
    rw [hpow0, hind0, mul_zero]
  · obtain ⟨hRaw, hpow_eq, _, _, hind_eq⟩ := h0a.2.2.1 hState
    set h := undilateDensity ρ
    set Q := undilateLaw P
    obtain ⟨h₀, h₀_meas, _, _, hRaw₀, _, hpow₀, hind₀⟩ := (h0a.1 hRaw).2.2.2.2.2.2.2.2
    have hInd₀ : IndirectCoulomb Q (raw.dxDensity h₀) = pairEnergy Q - raw.energy h₀ :=
      (h0a.1 hRaw₀).2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, hp_lim, f, _, _, _, hcond, hEn_lim, hPow_lim, hPair_lim⟩ :=
      h0c hN hRaw₀ h₀_meas
    set p := conditioningProb Q h₀
    set P_n := conditionedLaw Q h₀
    set h_n := fun n => conditionedDensity (p n) (f n)
    have hp_ev : ∀ᶠ n in atTop, p n ≠ 0 := by
      have hne : (1 : ℝ≥0∞) ≠ 0 := one_ne_zero
      exact hp_lim.eventually (isOpen_ne.mem_nhds hne)
    have hstep : ∀ᶠ n in atTop,
        -(a * raw.power (h_n n)) ≤ pairEnergy (P_n n) - raw.energy (h_n n) := by
      refine hp_ev.mono fun n hpn => ?_
      obtain ⟨hpr_pos, hRaw_n, hBall_n, hRange_n, _, _, _⟩ := hcond n hpn
      have hR : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have hM : (0 : ℝ) < ((n : ℝ) + 1) / (p n).toReal := div_pos (by positivity) hpr_pos
      have hCap_n : ∀ x, h_n n x ≤ ((n : ℝ) + 1) / (p n).toReal := fun x => (hRange_n x).2
      obtain ⟨hjit, hPair_jit, _, hEn_jit, hPow_jit⟩ :=
        h0d hN hR hM hRaw_n hBall_n hCap_n
      have hle_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          -(a * raw.power (jitterDensity (h_n n) ε)) ≤
            pairEnergy (jitterLaw (P_n n) ε) - raw.energy (jitterDensity (h_n n) ε) := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        obtain ⟨_, _, _, _, _, _, hSmoothε, _, hPosε, hRawε, _⟩ := hjit ε hε
        have hbd := hs N (jitterDensity (h_n n) ε) (jitterLaw (P_n n) ε) hN hSmoothε
          ⟨((n : ℝ) + 1) / (p n).toReal, jitterDecay N ((n : ℝ) + 1) ε, hPosε⟩ hRawε
        have hindε : IndirectCoulomb (jitterLaw (P_n n) ε)
            (raw.dxDensity (jitterDensity (h_n n) ε)) =
            pairEnergy (jitterLaw (P_n n) ε) - raw.energy (jitterDensity (h_n n) ε) :=
          (h0a.1 hRawε).2.2.2.2.2.1
        rwa [hindε] at hbd
      exact le_of_tendsto_of_tendsto ((hPow_jit.const_mul a).neg)
        (hPair_jit.sub hEn_jit) hle_eps
    have hRawBound : -(a * raw.power h₀) ≤ pairEnergy Q - raw.energy h₀ :=
      le_of_tendsto_of_tendsto ((hPow_lim.const_mul a).neg) (hPair_lim.sub hEn_lim) hstep
    rw [← hInd₀, hind₀, hpow₀, hind_eq, hpow_eq] at hRawBound
    have hc : 0 < c := c_pos
    have hdiv := div_le_div_of_nonneg_right hRawBound hc.le
    have hlhs : -(a * ∫ x : R3, ρ x ^ (4 / 3 : ℝ)) / c =
        -(a / c) * ∫ x : R3, ρ x ^ (4 / 3 : ℝ) := by ring
    have hrhs : c * IndirectCoulomb P ρ / c = IndirectCoulomb P ρ :=
      mul_div_cancel_left₀ _ hc.ne'
    rwa [hlhs, hrhs] at hdiv

end

end LiebOxford.Blueprint.T2.A
