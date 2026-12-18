import PhiCost
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def logFee (A x : ℝ) := if A < x then log x else 0
def logBase (d : ℕ) (A : ℝ) := 20 + (log A + (d:ℝ)/2 * log (2*π))
def coreFee (d : ℕ) (A R : ℝ) := logBase d A + R^2

variable {A R x : ℝ} {v : Vel d} {f : Vel d → ℝ}

lemma logFee_pos (hA : 2 ≤ A) (x : ℝ) : 0 ≤ logFee A x := by
  unfold logFee; split
  · apply log_nonneg; linarith
  exact le_rfl

lemma log_add_fee (hA : 2 ≤ A) (hx : 0 < x) : log x ≤ log A + logFee A x := by
  unfold logFee; split
  · exact le_add_of_nonneg_left (log_nonneg (by linarith))
  rw [add_zero]; exact log_le_log hx (by linarith)

lemma base_large (d : ℕ) (hA : 2 ≤ A) : 20 ≤ logBase d A := by
  have he : |sin (π/2)| ≤ |π/2| := Real.abs_sin_le_abs
  rw [Real.sin_pi_div_two,abs_one,abs_of_pos (by positivity : 0 < π/2)] at he
  have h := log_nonneg (by linarith : 1 ≤ 2*π)
  have ha := log_nonneg (show 1 ≤ A by linarith)
  exact le_add_of_nonneg_right (by positivity)

lemma core_large (d : ℕ) (hA : 2 ≤ A) (R : ℝ) : 20 ≤ coreFee d A R :=
  (base_large d hA).trans (le_add_of_nonneg_right (sq_nonneg _))

lemma ratio_general (hA : 2 ≤ A) (hf : 0 < f v) :
    logRatio f v ≤ (logBase d A-1) + ‖v‖^2 + logFee A (f v) := by
  rw [logRatio,log_div hf.ne' (maxwell_pos v).ne',log_maxwell_eq,logBase]
  nlinarith [log_add_fee hA hf]

lemma ratio_core (hA : 2 ≤ A) (hf : 0 < f v) (hr : ‖v‖ ≤ R) :
    logRatio f v ≤ coreFee d A R + logFee A (f v) := by
  unfold coreFee
  linarith [ratio_general hA hf,pow_le_pow_left₀ (norm_nonneg v) hr 2]

lemma ratio_tail (hA : 2 ≤ A) (hf : 0 < f v) (hr : 1 ≤ ‖v‖) (R : ℝ) :
    logRatio f v ≤ coreFee d A R * ‖v‖^2 + logFee A (f v) := by
  have hb : 0 ≤ logBase d A-1 := by linarith [base_large d hA]
  have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ hr (n:=2)) hb
  unfold coreFee
  nlinarith [ratio_general hA hf,mul_nonneg (sq_nonneg R) (sq_nonneg ‖v‖)]

end P23081.V3

