import FisherBudget
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {F G : Phase d → ℝ} {a γ : ℝ} {f g h : Density d} {A B : ℝ≥0∞}

lemma FisherBound.left_sum (u : FisherBound γ f h A) (v : FisherBound γ g h B)
    (hf : PositiveC1 f) (hg : PositiveC1 g) (hh : PositiveC1 h) :
    FisherBound γ (f+g) h (A+B) := by
  intro i j
  rw [show tensor2 (f+g) h = tensor2 f h + tensor2 g h by ext; simp [tensor2,add_mul]]
  exact (fisher_add (hf.tensor hh) (hg.tensor hh) γ i j).trans (add_le_add (u i j) (v i j))

lemma FisherBound.right_sum (u : FisherBound γ h f A) (v : FisherBound γ h g B)
    (hf : PositiveC1 f) (hg : PositiveC1 g) (hh : PositiveC1 h) :
    FisherBound γ h (f+g) (A+B) := by
  intro i j
  rw [show tensor2 h (f+g) = tensor2 h f + tensor2 h g by ext; simp [tensor2,mul_add]]
  exact (fisher_add (hh.tensor hf) (hh.tensor hg) γ i j).trans (add_le_add (u i j) (v i j))

lemma FisherBound.left_scale (u : FisherBound γ f h A)
    (hf : PositiveC1 f) (hh : PositiveC1 h) (ha : 0 < a) :
    FisherBound γ (a • f) h (ENNReal.ofReal a * A) := by
  intro i j
  rw [show tensor2 (a • f) h = a • tensor2 f h by ext; simp [tensor2,mul_assoc],
    fisher_scale (hf.tensor hh) ha]
  exact mul_le_mul_of_nonneg_left (u i j) (zero_le _)

lemma FisherBound.right_scale (u : FisherBound γ h f A)
    (hf : PositiveC1 f) (hh : PositiveC1 h) (ha : 0 < a) :
    FisherBound γ h (a • f) (ENNReal.ofReal a * A) := by
  intro i j
  rw [show tensor2 h (a • f) = a • tensor2 h f by ext; simp [tensor2,mul_left_comm],
    fisher_scale (hh.tensor hf) ha]
  exact mul_le_mul_of_nonneg_left (u i j) (zero_le _)

lemma FisherBound.mono (u : FisherBound γ f g A) (h : A ≤ B) : FisherBound γ f g B :=
  fun i j => (u i j).trans h

end P23081.V3

