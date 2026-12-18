import EnvelopeV3
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma maxwell_pos (v : Vel d) : 0 < maxwell v := by unfold maxwell; positivity

lemma maxwell_upper (v : Vel d) : maxwell v ≤ exp (-‖v‖^2/2) := by
  have h : |sin (π/2)| ≤ |π/2| := Real.abs_sin_le_abs
  rw [Real.sin_pi_div_two,abs_one,abs_of_pos (by positivity : 0 < π/2)] at h
  apply mul_le_of_le_one_left (exp_pos _).le
  apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
  have hd : (0:ℝ) ≤ d := by positivity
  linarith

lemma phi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi x := by
  unfold phi
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have b := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h) hx
  rw [mul_sub,mul_one,mul_inv_cancel₀ h.ne'] at b
  linarith

theorem hot_energy (v : Vel d) (hv : 8 ≤ ‖v‖^2) (x : ℝ)
    (hx : exp (-‖v‖^2/4) ≤ x) :
    ‖v‖^2 * x ≤ 8 * maxwell v * phi (x/maxwell v) := by
  have hm := maxwell_pos v
  have hp := (exp_pos _).trans_le hx
  have h : ‖v‖^2/4 ≤ log (x/maxwell v) := by
    rw [log_div hp.ne' hm.ne']
    have b := log_le_log hm (maxwell_upper v)
    have c := log_le_log (exp_pos _) hx
    rw [log_exp] at b c
    linarith
  have he : maxwell v * phi (x/maxwell v) = x*log (x/maxwell v)-x+maxwell v := by
    unfold phi
    rw [mul_add,mul_sub,← mul_assoc,mul_div_cancel₀ _ hm.ne',mul_one]
  rw [mul_assoc,he]
  nlinarith [mul_le_mul_of_nonneg_left h hp.le,mul_le_mul_of_nonneg_right hv hp.le]

def tailEnergy (R : ℝ) (f : Density d) :=
  ∫⁻ v : Vel d, if R < ‖v‖ then ENNReal.ofReal (‖v‖^2 * f v) else 0
def cold (d : ℕ) (R : ℝ) :=
  ∫⁻ v : Vel d, if R < ‖v‖ then ENNReal.ofReal (‖v‖^2 * exp (-‖v‖^2/4)) else 0

theorem energy_split {R m : ℝ} (hr : 3 ≤ R) (hm : 0 < m)
    {W : ℝ → ℝ} (hw : ∀ s ≥ R, m ≤ W s) (f : Density d) (hf : Measurable f) (hwg : Measurable W) :
    tailEnergy R f ≤ ENNReal.ofReal (8/m) * entropy W f + cold d R := by
  unfold tailEnergy entropy cold
  have hmeas : Measurable (fun v : Vel d => ENNReal.ofReal (W ‖v‖ * maxwell v * phi (f v / maxwell v))) := by
    unfold Density at f
    unfold maxwell phi
    fun_prop
  rw [← lintegral_const_mul _ hmeas]
  rw [← lintegral_add_left (measurable_const.mul hmeas)]
  apply lintegral_mono
  intro v
  dsimp only
  split_ifs with hv
  · by_cases hx : exp (-‖v‖^2/4) ≤ f v
    · apply le_add_right
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      apply (hot_energy v (by nlinarith) _ hx).trans
      have h : 8 ≤ 8/m * W ‖v‖ := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hm]
        linarith [hw _ hv.le]
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (maxwell_pos v).le)
        (phi_nonneg (div_nonneg ((exp_pos _).le.trans hx) (maxwell_pos v).le))
    · apply le_add_left
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_of_not_ge hx) (sq_nonneg _))
  · exact zero_le _
end P23081.V3
