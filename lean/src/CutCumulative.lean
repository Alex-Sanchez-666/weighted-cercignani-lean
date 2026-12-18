import WindowExamples
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def countStep (x : ℝ) := if 1 ≤ x then (1:ℝ) else 0
def logPart (x : ℝ) := log (max 1 x)
def countB (μ : Measure ℝ) (s : ℝ) := ∫ θ, countStep (s*θ) ∂μ
def sumB (μ : Measure ℝ) (s : ℝ) := ∫ θ, logPart (s*θ) ∂μ

variable {μ : Measure ℝ} {s x y : ℝ}

lemma countStep_nn (x : ℝ) : 0 ≤ countStep x := by unfold countStep; split <;> simp

lemma countStep_le (x : ℝ) : countStep x ≤ countKick x := by
  unfold countStep countKick
  split_ifs with h
  · rw [min_eq_left (one_le_pow₀ h)]
  · positivity

lemma countStep_mono : Monotone countStep := by
  intro x y h
  unfold countStep
  split_ifs <;> linarith

lemma part_nn (x : ℝ) : 0 ≤ logPart x := Real.log_nonneg (le_max_left _ _)

lemma part_le (x : ℝ) : logPart x ≤ logKick x :=
  Real.log_le_log (by positivity) (max_le (by linarith [sq_nonneg x])
    (by nlinarith [sq_nonneg (x-1)]))

lemma part_upper {x : ℝ} (hx : 0 ≤ x) : logKick x ≤ countKick x + 2*logPart x := by
  by_cases h : 1 ≤ x^2
  · rw [countKick,min_eq_left h]
    have hp : 1 ≤ x := by nlinarith
    have hi : 1+x^2 ≤ 2*x^2 := by linarith
    refine (Real.log_le_log (by positivity) hi).trans ?_
    have hp' := zero_lt_one.trans_le hp
    rw [logPart,max_eq_right hp,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [countKick,min_eq_right (not_le.mp h).le]
  exact (log_shape.upper x).trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (part_nn _)))

lemma cut_step {x : ℝ} (hx : 0 ≤ x) : 4 * countKick x ≤ 4 * countStep (2*x) + countKick (2*x) := by
  unfold countStep countKick
  split_ifs <;> simp only [min_def] <;> split_ifs <;> nlinarith

lemma int_countStep (hm : Integrable (fun θ : ℝ => θ^2) μ) (s : ℝ) :
    Integrable (fun θ => countStep (s*θ)) μ := by
  refine (intH hm s).mono' (countStep_mono.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
  filter_upwards with θ
  rw [Real.norm_of_nonneg (countStep_nn _),← mul_pow]
  exact countStep_le _

lemma int_part (hm : Integrable (fun θ : ℝ => θ^2) μ) (s : ℝ) :
    Integrable (fun θ => logPart (s*θ)) μ := by
  refine (intJ hm s).mono' (by apply Measurable.aestronglyMeasurable; unfold logPart; fun_prop) ?_
  filter_upwards with θ
  rw [Real.norm_of_nonneg (part_nn _),← mul_pow]
  exact part_le _

end P23081.V3

