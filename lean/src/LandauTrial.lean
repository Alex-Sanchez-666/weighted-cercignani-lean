import GaussianLevels
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ : ℝ}

theorem landau_trial [NeZero d] (hg : -(d:ℝ) < γ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {R τ a t : ℝ} {u : Vel d},
      ‖u‖ = R → Balanced d ((d:ℝ)/t^2) R τ a t →
      landau γ (trial (cool t) u τ a t) ≤
        ENNReal.ofReal (L * (a * power (γ+2) R)) := by
  obtain ⟨K,hK,hk⟩ := translated_budget hg
  let M := (d:ℝ≥0∞)^2 * 6 * K
  have hM : M ≠ ⊤ := by unfold M; finiteness
  refine ⟨max 1 M.toReal,by positivity,?_⟩
  intro R τ a t u hu h
  have hc : 0 < 1-2*a := by
    have hh := h.small
    unfold portion at hh
    linarith [h.tail]
  have hc' : 1-2*a ≤ 1 := by linarith [h.hot]
  have hr := h.shell
  have h₀ := translated_pos h.low (0:Vel d)
  have h₁ := translated_pos h.low u
  have h₂ := translated_pos h.low (-u)
  have hd : ‖-u - u‖ = 2*R := (norm_sub_rev _ _).trans ((opposite_dist u).trans (by rw [hu]))
  have hh := fisher_trio h₀ h₁ h₂ hc hc' h.hot h.hot_le
    (fisher_self h.low γ 0) (fisher_self h.low γ u) (fisher_self h.low γ (-u))
    (hk h.low h.high hr (by simp [hu]) (by simp [hu]; linarith))
    (hk h.low h.high hr (by simp [hu]) (by simp [hu]; linarith))
    (hk h.low h.high hr (by simp [hu]) (by simp [hu]; linarith))
    (hk h.low h.high hr (by simp [hu]) (by simp [hu]; linarith))
    (hk h.low h.high hr (by rw [opposite_dist,hu]; linarith) (by rw [opposite_dist,hu]))
    (hk h.low h.high hr (by rw [hd]; linarith) hd.le)
  rw [trial_gauss]
  refine (hh.landau_le ((h₀.scale hc).add ((h₁.add h₂).scale h.hot))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul h.hot.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show M ≤ ENNReal.ofReal (max 1 M.toReal) from
      (ENNReal.ofReal_toReal hM).ge.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    (zero_le _))
  unfold M
  exact le_of_eq (by ring)

end P23081.V3

