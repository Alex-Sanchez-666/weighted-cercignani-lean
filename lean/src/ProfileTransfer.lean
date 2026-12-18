import ProfileScale
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ}

lemma Profile.remote (h : Profile P) (d : ℕ) :
    ∃ N : ℕ, ∀ n L R, 8 ≤ R → ∀ v y : Vel d, ∀ r : ℝ,
      R/2 < r → r/4 ≤ ‖v‖ → ‖y‖ ≤ 2*r →
      bandWt P n L r * mm v ≤ residual N R v * capWt P n ‖y‖ := by
  obtain ⟨N,hN⟩ := h.polynomial
  refine ⟨N,?_⟩
  intro n L R hR v y r hr hx hy
  have hx' : 1 ≤ ‖v‖ := by linarith
  have hr' : 1 ≤ r := by linarith
  have ht : 1 ≤ max 1 ‖y‖ := le_max_left _ _
  have hq : max 1 ‖y‖ ≤ 2*r := max_le (by linarith) hy
  have he : max (r / max 1 ‖y‖) (max 1 ‖y‖ / r) ≤ 8*‖v‖ := by
    apply max_le
    · refine (div_le_self (by linarith : 0 ≤ r) ht).trans (by linarith)
    · exact (div_le_self (by linarith : 0 ≤ max 1 ‖y‖) hr').trans (by linarith)
  have hn : (1:ℝ≥0∞) ≤ ENNReal.ofReal ((16*‖v‖)^N) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))
  have hi : bandWt P n L r ≤ ENNReal.ofReal ((16*‖v‖)^N) * capWt P n ‖y‖ := by
    have ho : bandWt P n L r ≤ capWt P n r := by
      unfold bandWt; by_cases hz : r ∈ Ici (4*L) <;> simp [hz]
    refine ho.trans (trunc_le ?_ hn n)
    rw [wt,wt,max_eq_right hr',← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((hN _ _ hr' ht).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by have hx : 0 < r := (by linarith); positivity) (by linarith) N)
        (h.pos _ ht).le))
  apply le_trans (mul_le_mul_of_nonneg_right hi (zero_le _))
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  rw [mm,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (maxwell_upper v) (by positivity)).trans
    (crush_power N hx' (by linarith) (by linarith))

theorem Profile.weights (h : Profile P) (d : ℕ) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C ≠ ⊤ ∧ ∃ N : ℕ, ∀ n L R, 1 ≤ L → 8*L ≤ R →
      TailWeights (capWt P n) (bandWt P n L) (residual (d:=d) N R) C L R := by
  obtain ⟨C,hc,hc',hu⟩ := h.close
  obtain ⟨N,hN⟩ := h.remote d
  refine ⟨C,hc,hc',N,?_⟩
  intro n L R hL hR
  constructor
  · intro x r hx hr ht
    rw [bandWt,indicator_of_mem (show r ∈ Ici (4*L) from (by linarith : 4*L ≤ r))]
    exact hu _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
  · intro x r hr hx ht
    rw [bandWt,indicator_of_mem (show r ∈ Ici (4*L) from (by linarith : 4*L ≤ r))]
    exact hu _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
  · intro v y r hr hx _ hy
    exact hN n L R (by linarith) v y r hr hx hy
  · intro r _ hr
    exact indicator_of_notMem (show r ∉ Ici (4*L) from not_le_of_gt hr) _

theorem band_raw_bound {b : Kernel} (d : ℕ) (γ : ℝ)
    (n : ℝ≥0∞) {L : ℝ} (hL : 1 ≤ L) (r : ℝ) (_hr : 0 < r) :
    bandWt (rawA d b γ) n L r ≤ ENNReal.ofReal (rawA d b γ r) := by
  by_cases ht : r ∈ Ici (4*L)
  · rw [bandWt,indicator_of_mem ht,capWt,wt,max_eq_right (by linarith [show 4*L ≤ r from ht])]
    exact min_le_left _ _
  · simp [bandWt,ht]

end P23081.V3

