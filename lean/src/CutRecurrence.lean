import CutCumulative
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {s t : ℝ}

lemma Angular.cut_low (h : Angular d b) (s : ℝ) :
    countB (beta d b) s ≤ H (beta d b) s ∧ sumB (beta d b) s ≤ J (beta d b) s := by
  rw [← count_value,← log_value]
  exact ⟨integral_mono (int_countStep h.second s) (count_shape.integrable h s) (fun _ => countStep_le _),
    integral_mono (int_part h.second s) (log_shape.integrable h s) (fun _ => part_le _)⟩

lemma Angular.cut_upper (h : Angular d b) (hs : 0 ≤ s) :
    J (beta d b) s ≤ H (beta d b) s + 2*sumB (beta d b) s := by
  rw [← log_value,← count_value,angularValue,angularValue,sumB,← integral_const_mul,
    ← integral_add (count_shape.integrable h _) ((int_part h.second s).const_mul _)]
  apply integral_mono_ae (log_shape.integrable h _)
    ((count_shape.integrable h _).add ((int_part h.second s).const_mul _))
  filter_upwards [beta_ae d b] with θ hθ
  exact part_upper (mul_nonneg hs hθ.1.le)

lemma Angular.cut_double (h : Angular d b) (hs : 0 ≤ s) :
    4*H (beta d b) s ≤ 4*countB (beta d b) (2*s) + H (beta d b) (2*s) := by
  rw [← count_value,angularValue,angularValue,countB,← integral_const_mul,← integral_const_mul,
    ← integral_add ((int_countStep h.second (2*s)).const_mul _) (count_shape.integrable h _)]
  apply integral_mono_ae ((count_shape.integrable h _).const_mul _)
    (((int_countStep h.second _).const_mul _).add (count_shape.integrable h _))
  filter_upwards [beta_ae d b] with θ hθ
  simpa only [mul_assoc] using cut_step (mul_nonneg hs hθ.1.le)

lemma Angular.cut_order (h : Angular d b) (hst : s ≤ t) :
    countB (beta d b) s ≤ countB (beta d b) t := by
  apply integral_mono_ae (int_countStep h.second _) (int_countStep h.second _)
  filter_upwards [beta_ae d b] with θ hθ
  exact countStep_mono (mul_le_mul_of_nonneg_right hst hθ.1.le)

lemma Angular.cut_amplify (h : Angular d b) (s : ℝ) :
    log 2 * countB (beta d b) s ≤ sumB (beta d b) (2*s) := by
  rw [countB,sumB,← integral_const_mul]
  apply integral_mono ((int_countStep h.second s).const_mul _) (int_part h.second _)
  intro θ
  dsimp only [countStep]
  split_ifs with hs
  · rw [mul_one,logPart]
    exact Real.log_le_log (by norm_num) ((show 2 ≤ 2*s*θ by linarith).trans (le_max_right _ _))
  rw [mul_zero]
  exact part_nn _

end P23081.V3

