import BeltTransfer
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma power_spread {q x y M : ℝ} {N : ℕ} (hq : q ∈ Icc 0 (N:ℝ))
    (hM : 1 ≤ M) (hx : 1 ≤ x) (hy : 1 ≤ y) (he : x ≤ M*y) :
    power q x ≤ M^N*power q y := by
  have hy' : 0 < y := by linarith
  have hM' : 0 < M := by linarith
  unfold power
  refine (Real.rpow_le_rpow (by linarith : 0 ≤ x) he hq.1).trans ?_
  rw [Real.mul_rpow hM'.le hy'.le,← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hM hq.2) (by positivity)

def spreadFee (N : ℕ) := ENNReal.ofReal ((4:ℝ)^N)
lemma spreadFee_one (N : ℕ) : 1 ≤ spreadFee N :=
  ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by norm_num))
lemma spread_fin (N : ℕ) : spreadFee N ≠ ⊤ := ENNReal.ofReal_ne_top

lemma close_power {q x y : ℝ} {N : ℕ} (hq : q ∈ Icc 0 (N:ℝ))
    (n : ℝ≥0∞) (hx : 1 ≤ x) (hy : 1 ≤ y) (he : x ≤ 4*y) :
    capWt (power q) n x ≤ spreadFee N * capWt (power q) n y := by
  apply trunc_le _ (spreadFee_one N)
  rw [wt,wt,max_eq_right hx,max_eq_right hy,spreadFee,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (power_spread hq (by norm_num) hx hy he)

lemma remote_power {q : ℝ} {N : ℕ} (hq : q ∈ Icc 0 (N:ℝ)) (d : ℕ) :
    ∀ n L R, 8 ≤ R → ∀ v y : Vel d, ∀ r : ℝ,
      R/2 < r → r/4 ≤ ‖v‖ → ‖y‖ ≤ 2*r →
      bandWt (power q) n L r * mm v ≤ residual N R v * capWt (power q) n ‖y‖ := by
  intro n L R hR v y r hr hx _hy
  have hx' : 1 ≤ ‖v‖ := by linarith
  have hr' : 1 ≤ r := by linarith
  have ht : 1 ≤ max 1 ‖y‖ := le_max_left _ _
  have hn : (1:ℝ≥0∞) ≤ ENNReal.ofReal ((16*‖v‖)^N) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))
  have hi : bandWt (power q) n L r ≤ ENNReal.ofReal ((16*‖v‖)^N) * capWt (power q) n ‖y‖ := by
    have ho : bandWt (power q) n L r ≤ capWt (power q) n r := by
      unfold bandWt; by_cases hz : r ∈ Ici (4*L) <;> simp [hz]
    refine ho.trans (trunc_le ?_ hn n)
    rw [wt,wt,max_eq_right hr',← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (power_spread hq (by linarith)
      (by linarith) ht (by
        linarith [mul_le_mul_of_nonneg_left ht (norm_nonneg v)]))
  apply le_trans (mul_le_mul_of_nonneg_right hi (zero_le _))
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  rw [mm,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (maxwell_upper v) (by positivity)).trans
    (crush_power N hx' (by linarith) (by linarith))


end P23081.V3

