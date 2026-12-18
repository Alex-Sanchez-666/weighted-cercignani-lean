import PaperEstimate
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

variable {k a b q : ℝ} {g : ℝ → ℝ}

noncomputable def logPrefactor := log (√(2/π)/(4*π))

theorem logPrefactorEq : logPrefactor = -(3/2)*log (2*π) := by
  have hp : 0 < π := Real.pi_pos
  unfold logPrefactor
  rw [log_div (by positivity) (by positivity),log_sqrt (by positivity),
    log_div (by norm_num) hp.ne',log_mul (by norm_num) hp.ne',log_mul (by norm_num) hp.ne',
    show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  ring

theorem prefactorNegative : 1+logPrefactor < 0 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < (2*π)⁻¹)
  rw [log_inv] at h
  have hu : (2*π)⁻¹ < 1/3 := by rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.sin_le Real.pi_div_two_pos.le,Real.sin_pi_div_two])
  rw [logPrefactorEq]
  linarith

theorem logMaxwellEq (x : R3) : log (M x) = logPrefactor - ‖x‖^2/2 := by
  unfold M gaussian logPrefactor
  rw [log_mul (by positivity) (by positivity),log_exp,sub_eq_add_neg]

noncomputable def weightedH (q : ℝ) (f : R3 → ℝ) :=
  ∫ x, speed x^q*f x*log (f x)

theorem weightedMaxwellInt (q : ℝ) : Integrable (fun x => speed x^q*M x*log (M x)) := by
  have h2 : Integrable (fun x => M x*speed x^q*‖x‖^2) := by
    apply (weightInt (q+2)).mono'
    · have hm := (speedPowerContinuous q).measurable
      have hm' : Measurable M := by unfold M gaussian; fun_prop
      fun_prop
    filter_upwards with x
    have hp := Mpos x
    have hs := speed_pos x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),rpow_add hs,rpow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by simp [speed]) 2) (by positivity)
  apply (((weightInt q).mul_const logPrefactor).sub (h2.div_const 2)).congr
  filter_upwards with x
  rw [logMaxwellEq]
  simp only [Pi.sub_apply]
  ring
end P23081
