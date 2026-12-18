import WindowExamples
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def stepLog (x : ℝ) := if |x| ≤ 1 then x^2 else 1+log |x|

lemma step_shape : KickShape stepLog := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold stepLog
    apply Measurable.ite (measurableSet_le measurable_id.abs measurable_const) <;> fun_prop
  · intro x
    unfold stepLog countKick
    split_ifs with h
    · nlinarith [min_le_right (1:ℝ) (x^2)]
    linarith [min_le_left (1:ℝ) (x^2),log_nonneg (le_of_not_ge h)]
  · intro x
    unfold stepLog
    split_ifs with h
    · exact le_rfl
    have hh := lt_of_not_ge h
    nlinarith [log_le_sub_one_of_pos (zero_lt_one.trans hh),sq_abs x]
  intro x hx q hq
  rw [stepLog,abs_of_pos (zero_lt_one.trans_le hx)]
  have hp := Real.one_le_rpow hx hq.le
  have h₁ := Real.log_le_rpow_div (zero_le_one.trans hx) hq
  rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
  split_ifs with h
  · nlinarith [show 0 ≤ x^q / q by positivity]
  linarith [Real.log_nonneg hx]

lemma step_log_compare (x : ℝ) :
    stepLog x ≤ 3*logKick x ∧ logKick x ≤ 2*stepLog x := by
  have hh := log_below x
  unfold stepLog
  split_ifs with h
  · have hq : x^2 ≤ 1 := by nlinarith [sq_abs x,abs_nonneg x]
    rw [countKick,min_eq_right hq] at hh
    constructor <;> nlinarith [log_shape.upper x]
  have hx := lt_of_not_ge h
  have ho := zero_lt_one.trans hx
  rw [countKick,min_eq_left (show 1 ≤ x^2 by nlinarith [sq_abs x])] at hh
  unfold logKick at *
  constructor
  · linarith [log_le_log ho (show |x| ≤ 1+x^2 by nlinarith [sq_abs x])]
  apply le_trans (log_le_log (show 0 < 1+x^2 by positivity)
    (show 1+x^2 ≤ 2*|x|^2 by nlinarith [sq_abs x]))
  rw [log_mul (by norm_num) (by positivity),log_pow]
  norm_num
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem step_int {b : ℝ → ℝ} (hb : Angular d b) (s : ℝ) :
    angularValue (beta d b) stepLog s ≤ 3*J (beta d b) s ∧
      J (beta d b) s ≤ 2*angularValue (beta d b) stepLog s := by
  rw [← log_value]
  unfold angularValue
  rw [← integral_const_mul,← integral_const_mul]
  have hi := step_shape.integrable hb s
  have hj := log_shape.integrable hb s
  exact ⟨integral_mono hi (hj.const_mul _) (fun θ => (step_log_compare _).1),
    integral_mono hj (hi.const_mul _) (fun θ => (step_log_compare _).2)⟩

end P23081.V3

