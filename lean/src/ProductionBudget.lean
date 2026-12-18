import PacketIntegral
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def PairBudget (B : Kernel) (f g h : Vel d → ℝ) (x : ℝ) :=
  0 ≤ x ∧ debit B f (tensor2 g h) ≤ ENNReal.ofReal x

variable {B : Kernel} {f g h j : Vel d → ℝ} {x y a : ℝ}

lemma PairBudget.mono (h : PairBudget B f g j x) (hxy : x ≤ y) : PairBudget B f g j y :=
  ⟨h.1.trans hxy,h.2.trans (ENNReal.ofReal_le_ofReal hxy)⟩

lemma PairBudget.left [NeZero d] (ha : PairBudget B f g j x) (hb : PairBudget B f h j y)
    (hB : Measurable (uncurry B)) (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) (hj : Measurable j) :
    PairBudget B f (g+h) j (x+y) := by
  refine ⟨add_nonneg ha.1 hb.1,?_⟩
  rw [show tensor2 (g+h) j = tensor2 g j + tensor2 h j by
    funext p; simp [tensor2,add_mul], ENNReal.ofReal_add ha.1 hb.1]
  exact (debit_add hB hf (tensor_meas hg hj) (tensor_meas hh hj)).trans (add_le_add ha.2 hb.2)

lemma PairBudget.right [NeZero d] (ha : PairBudget B f j g x) (hb : PairBudget B f j h y)
    (hB : Measurable (uncurry B)) (hf : Measurable f)
    (hj : Measurable j) (hg : Measurable g) (hh : Measurable h) :
    PairBudget B f j (g+h) (x+y) := by
  refine ⟨add_nonneg ha.1 hb.1,?_⟩
  rw [show tensor2 j (g+h) = tensor2 j g + tensor2 j h by
    funext p; simp [tensor2,mul_add], ENNReal.ofReal_add ha.1 hb.1]
  exact (debit_add hB hf (tensor_meas hj hg) (tensor_meas hj hh)).trans (add_le_add ha.2 hb.2)

lemma PairBudget.sleft (h : PairBudget B f g j x) (ha : 0 ≤ a) :
    PairBudget B f (a • g) j (a*x) := by
  refine ⟨mul_nonneg ha h.1,?_⟩
  rw [show tensor2 (a • g) j = a • tensor2 g j by
    funext p; simp [tensor2,mul_assoc],debit_scale _ _ _ ha,ENNReal.ofReal_mul ha]
  exact mul_le_mul_of_nonneg_left h.2 (zero_le _)

lemma PairBudget.sright (h : PairBudget B f g j x) (ha : 0 ≤ a) :
    PairBudget B f g (a • j) (a*x) := by
  refine ⟨mul_nonneg ha h.1,?_⟩
  rw [show tensor2 g (a • j) = a • tensor2 g j by
    funext p; simp [tensor2,mul_left_comm],debit_scale _ _ _ ha,ENNReal.ofReal_mul ha]
  exact mul_le_mul_of_nonneg_left h.2 (zero_le _)

end P23081.V3

