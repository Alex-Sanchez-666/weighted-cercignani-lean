import PowerCostLaw
import BorderAngular
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P Q R : ℝ → ℝ} {p q : ℝ}

lemma Below.self (P : ℝ → ℝ) : Below P P :=
  ⟨1,zero_lt_one,Eventually.of_forall fun x => by simp⟩

lemma Comparable.chain (h : Comparable P Q) (hi : Comparable Q R) : Comparable P R :=
  ⟨h.1.trans hi.1,hi.2.trans h.2⟩

lemma Comparable.back (h : Comparable P Q) (v) : Below P v ↔ Below Q v :=
  ⟨h.2.trans,h.1.trans⟩

lemma Comparable.same (h : ∀ᶠ x in atTop, P x = Q x) : Comparable P Q := by
  constructor <;> refine ⟨1,zero_lt_one,?_⟩ <;>
    filter_upwards [h] with x hx <;> simp [hx]

lemma PowerScale.of_cmp (h : PowerScale Q p) (ht : Comparable P Q) : PowerScale P p :=
  ⟨h.1.trans ht.2,fun _ he => ht.1.trans (h.2 _ he)⟩

lemma Comparable.scaling (h : Comparable P (power p)) : PowerScale P p :=
  ⟨h.2,fun ε he => h.1.trans ((power_test _ _).mpr (by linarith))⟩

def ramp (q : ℝ) (P : ℝ → ℝ) (s : ℝ) := s^q * P s

lemma Below.ramp (h : Below P Q) (q : ℝ) : Below (V3.ramp q P) (V3.ramp q Q) := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (0:ℝ)] with x hx ht
  rw [V3.ramp,V3.ramp,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

lemma Comparable.ramp (h : Comparable P Q) (q : ℝ) :
    Comparable (V3.ramp q P) (V3.ramp q Q) :=
  ⟨h.1.ramp q,h.2.ramp q⟩

lemma ramp_power (q p : ℝ) : Comparable (ramp q (power p)) (power (q+p)) := by
  apply Comparable.same
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [ramp,power,power,Real.rpow_add hx]

lemma PowerScale.ramp (h : PowerScale P p) (q : ℝ) :
    PowerScale (V3.ramp q P) (q+p) := by
  refine ⟨(ramp_power _ _).2.trans (h.1.ramp q),?_⟩
  intro ε he
  rw [add_assoc]
  exact ((h.2 ε he).ramp q).trans (ramp_power _ _).1

lemma scale_quotient (h : PowerScale P p) : PowerScale (quotientCost P) (p-2) := by
  rw [show p-2 = -2+p by ring]
  apply (h.ramp (-2)).of_cmp
  apply Comparable.same
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [quotientCost,ramp,Real.rpow_neg hx.le,Real.rpow_two,div_eq_mul_inv,mul_comm]

end P23081.V3

