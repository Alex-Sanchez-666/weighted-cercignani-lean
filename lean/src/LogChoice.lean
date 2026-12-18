import LogPartner
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def overRatio (f : Vel d → ℝ) := {v | ‖v‖^2 * maxwell v < f v}
def hotLog (f : Vel d → ℝ) := (overRatio f).indicator (fun _ => (1:ℝ))

lemma ratio_big {r θ x : ℝ} (hx : 80*exp 1 ≤ x) (hr : 1 ≤ r)
    (hs : r ≤ 2*x) (ha : θ ∈ front) :
    16 * exp (1 + smallFactor * (logCost r θ*1)) ≤ x^2 := by
  have h₁ : 1 ≤ x := by linarith [add_one_le_exp 1]
  have h₂ : θ ≤ 2 := by linarith [ha.2,pi_le_four]
  have h₃ : r*θ ≤ 4*x := by nlinarith
  have h₄ := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ r) ha.1.le) h₃ 2
  have h₅ : 0 ≤ logCost r θ := log_nonneg (le_add_of_nonneg_right (by positivity))
  have hh : exp (smallFactor * (logCost r θ*1)) ≤ 5*x := by
    have he : exp (smallFactor * (logCost r θ*1))^2 ≤ exp (logCost r θ) := by
      rw [sq,← exp_add,exp_le_exp]
      unfold smallFactor
      linarith
    rw [logCost,exp_log (by positivity),← mul_pow] at he
    rw [logCost,← mul_pow]
    nlinarith
  rw [exp_add]
  nlinarith [mul_le_mul_of_nonneg_left hh (exp_pos 1).le, mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ x)]

variable {f : Vel d → ℝ} {R : ℝ}

theorem high_ratio_meas (hf : Measurable f) : MeasurableSet (overRatio f) :=
  measurableSet_lt (by fun_prop) hf

@[fun_prop] theorem hotLog_meas (hf : Measurable f) : Measurable (hotLog f) :=
  measurable_const.indicator (high_ratio_meas hf)

theorem hotLog_choice (hf : Measurable f) (hr : 80*exp 1 ≤ R) :
    Selection logCost smallFactor R f (hotLog f) := by
  refine ⟨hotLog_meas hf,?_,?_⟩
  · intro v; by_cases h : v ∈ overRatio f <;> simp [hotLog,h]
  · intro v hv h r θ h₁ h₂ ha
    have hh : v ∈ overRatio f := by
      by_contra hn
      simp [hotLog,hn] at h
    rw [hotLog,indicator_of_mem hh]
    exact (mul_le_mul_of_nonneg_right (ratio_big (hr.trans hv.le) h₁ h₂ ha)
      (maxwell_pos v).le).trans (le_of_lt hh)

theorem smallFactor_pos : 0 < smallFactor := by unfold smallFactor; norm_num

end P23081.V3

