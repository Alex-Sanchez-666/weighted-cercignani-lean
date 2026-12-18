import LogProfile
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {p q a b : ℝ}

lemma powLog_compare (q a : ℝ) : Comparable (logWeight q a) (powLog q a) := by
  have hh : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ log x ∧ log (exp 1+x) ≤ 2*log x ∧
      log x ≤ 2*log (exp 1+x) := by
    filter_upwards [eventually_ge_atTop (exp 1)] with x hx
    have hx' : 2 ≤ x := by linarith [add_one_le_exp (1:ℝ)]
    have hp : 0 < x := by linarith
    have hl : 1 ≤ log x := by simpa only [log_exp] using log_le_log (exp_pos 1) hx
    refine ⟨by linarith,hl,?_,?_⟩
    · rw [← show log (x^2) = 2*log x by rw [Real.log_pow]; norm_num]
      exact log_le_log (by positivity) (by nlinarith)
    linarith [log_le_log hp (le_add_of_nonneg_left (exp_pos 1).le)]
  constructor
  · refine ⟨2^|q| * 2^|a|,by positivity,?_⟩
    filter_upwards [hh] with x h
    obtain ⟨hx,ht,h₁,h₂⟩ := h
    have hu := shifted_log (zero_le_one.trans hx)
    rw [logWeight,powLog,mul_mul_mul_comm ((2:ℝ)^|q|)]
    exact mul_le_mul (power_close q (by linarith) hx (by linarith) (by linarith))
      (power_close a hu ht h₁ h₂) (Real.rpow_nonneg (zero_le_one.trans hu) _) (by positivity)
  refine ⟨2^|q| * 2^|a|,by positivity,?_⟩
  filter_upwards [hh] with x h
  obtain ⟨hx,ht,h₁,h₂⟩ := h
  have hu := shifted_log (zero_le_one.trans hx)
  rw [logWeight,powLog,mul_mul_mul_comm ((2:ℝ)^|q|)]
  exact mul_le_mul (power_close q hx (by linarith) (by linarith) (by linarith))
    (power_close a ht hu h₂ h₁) (Real.rpow_nonneg (zero_le_one.trans ht) _) (by positivity)

end P23081.V3

