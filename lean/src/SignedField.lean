import SignedClassification
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def changePair (g : Vel d → ℝ) := variation g (root maxwell)
def sqWeighted (g : Vel d → ℝ) (W : ℝ → ℝ≥0∞) (x : Vel d) :=
  W ‖x‖ * field2 g x
def fullCost (g : Vel d → ℝ) (W : ℝ → ℝ≥0∞) := ∫⁻ x, sqWeighted g W x
def farCost (g : Vel d → ℝ) (W : ℝ → ℝ≥0∞) (R : ℝ) :=
  ∫⁻ x, tailFn R (sqWeighted g W) x

variable {g : Vel d → ℝ} {W : ℝ → ℝ≥0∞}

@[fun_prop] lemma sqWeighted_meas (hg : Measurable g) (hw : Measurable W) :
    Measurable (sqWeighted g W) :=
  (hw.comp measurable_norm).mul (field2_meas hg)

@[fun_prop] lemma changePair_meas (hg : Measurable g) : Measurable (changePair g) := by
  unfold changePair variation tensor2 root; fun_prop

lemma left_linear_sq (g : Vel d → ℝ) (p : Phase d) :
    ENNReal.ofReal ((g p.1 * √(maxwell p.2))^2) = field2 g p.1 * mm p.2 := by
  rw [mul_pow,Real.sq_sqrt (maxwell_pos _).le,ENNReal.ofReal_mul (sq_nonneg _)]
  rfl

lemma right_linear_sq (g : Vel d → ℝ) (p : Phase d) :
    ENNReal.ofReal ((√(maxwell p.1) * g p.2)^2) = mm p.1 * field2 g p.2 := by
  rw [mul_pow,Real.sq_sqrt (maxwell_pos _).le,ENNReal.ofReal_mul (maxwell_pos _).le]
  rfl

lemma linear_path_point (g : Vel d → ℝ) (p q : Phase d) :
    field2 g p.1 * mm p.2 ≤ 4 * (deltaSq (changePair g) (p,q) + mm p.1 * field2 g p.2 +
      field2 g q.1 * mm q.2 + mm q.1 * field2 g q.2) := by
  have he : g p.1 * √(maxwell p.2) = (changePair g p - changePair g q) +
      (-(√(maxwell p.1) * g p.2)) + changePair g q := by
    simp only [changePair,variation,tensor2,root,Pi.add_apply]; ring
  rw [← left_linear_sq,he]
  refine (sum_sq_le _ _).trans ?_
  have hi := sum_sq_le (changePair g p - changePair g q) (-(√(maxwell p.1) * g p.2))
  rw [neg_sq,right_linear_sq,sub_sq_comm] at hi
  have hj := sum_sq_le (g q.1 * √(maxwell q.2)) (√(maxwell q.1) * g q.2)
  rw [left_linear_sq,right_linear_sq] at hj
  refine (mul_le_mul_of_nonneg_left (add_le_add hi hj) (zero_le 2)).trans_eq ?_
  dsimp only [deltaSq]; ring

end P23081.V3

