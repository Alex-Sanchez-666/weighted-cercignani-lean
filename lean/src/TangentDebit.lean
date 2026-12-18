import CollisionLinear
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def incLoss (f : Vel d → ℝ) (A : Phase d → ℝ) (z : Event d) :=
  if tensor2 f f z.2 ≤ tensor2 f f z.1 then
    ENNReal.ofReal (supporting (tensor2 f f z.1) (tensor2 f f z.2) (A z.1) (A z.2)) else 0

def debit (B : Kernel) (f : Vel d → ℝ) (A : Phase d → ℝ) :=
  collisions B (incLoss f A)

variable {B : Kernel} {f g : Vel d → ℝ} {A C : Phase d → ℝ}

@[fun_prop] lemma tensor_meas (hf : Measurable f) (hg : Measurable g) :
    Measurable (tensor2 f g) := by unfold tensor2; fun_prop

@[fun_prop] lemma incLoss_meas (hf : Measurable f) (ha : Measurable A) :
    Measurable (incLoss f A) := by
  unfold incLoss supporting
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

lemma debit_add [NeZero d] (hb : Measurable (uncurry B)) (hf : Measurable f)
    (ha : Measurable A) (hc : Measurable C) :
    debit B f (A+C) ≤ debit B f A + debit B f C := by
  rw [debit,debit,debit,← collision_sum hb (incLoss_meas hf ha) (incLoss_meas hf hc)]
  apply collision_order; intro z
  simp only [incLoss,Pi.add_apply,supporting_add]
  split
  · exact ENNReal.ofReal_add_le
  · simp

lemma debit_scale (B : Kernel) (f : Vel d → ℝ) (A : Phase d → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    debit B f (c • A) = ENNReal.ofReal c * debit B f A := by
  unfold debit collisions
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro v; dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro w; dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro σ; dsimp only
  rw [mul_left_comm (ENNReal.ofReal c)]
  congr 1
  simp only [incLoss,Pi.smul_apply,smul_eq_mul,supporting_scale,ENNReal.ofReal_mul hc]
  split <;> simp

end P23081.V3

