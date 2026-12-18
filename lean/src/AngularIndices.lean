import ScaleRules
import BracketProfile
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν η γ a p ε : ℝ} {P Q : ℝ → ℝ}

lemma Below.sub_power (h : Below P Q) (ha : 0 < a) :
    Below (fun s => P (s^a)) (fun s => Q (s^a)) := by
  obtain ⟨k,hk,hh⟩ := h
  exact ⟨k,hk,(tendsto_rpow_atTop ha).eventually hh⟩

lemma rescale_power (a p : ℝ) :
    Comparable (fun s => power p (s^a)) (power (a*p)) := by
  apply Comparable.same
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [power,power,Real.rpow_mul hx]

lemma PowerScale.sub_power (h : PowerScale P p) (ha : 0 < a) :
    PowerScale (fun s => P (s^a)) (a*p) := by
  refine ⟨(rescale_power _ _).2.trans (h.1.sub_power ha),?_⟩
  intro ε he
  have hh := ((h.2 _ (div_pos he ha)).sub_power ha).trans (rescale_power _ _).1
  rwa [mul_add,mul_div_cancel₀ _ ha.ne'] at hh

lemma count_at_zero {b : ℝ → ℝ} (h : PowerAngular d b 0) :
    Comparable (H (beta d b)) log := by
  simpa only [count_value,one_mul] using h.outer count_shape count_outer

lemma log_at_zero {b : ℝ → ℝ} (h : PowerAngular d b 0) :
    Comparable (J (beta d b)) (fun s => log s ^ 2) := by
  simpa only [log_value,sq] using h.outer log_shape log_outer

structure CountLaw (d : ℕ) (b : ℝ → ℝ) (ν : ℝ) : Prop extends Angular d b where
  count : PowerScale (H (beta d b)) ν
  cost : PowerScale (J (beta d b)) ν

lemma pure_log_scale (p : ℝ) (hp : 0 ≤ p) : PowerScale (fun x => (log x)^p) 0 := by
  simpa only [Real.rpow_zero,one_mul] using log_scale_power 0 p hp

lemma PowerAngular.count_law {b : ℝ → ℝ} (h : PowerAngular d b ν) : CountLaw d b ν := by
  rcases h.range.1.eq_or_lt with he|he
  · subst ν
    have hh : PowerScale log 0 := by simpa using pure_log_scale 1 zero_le_one
    have hj : PowerScale (fun x => log x ^ 2) 0 := by
      simpa only [Real.rpow_two] using pure_log_scale 2 (by norm_num)
    exact ⟨h.toAngular,hh.of_cmp (count_at_zero h),hj.of_cmp (log_at_zero h)⟩
  have hh := h.measured he count_shape
  have hj := h.measured he log_shape
  rw [count_value] at hh
  rw [log_value] at hj
  exact ⟨h.toAngular,hh.scaling,hj.scaling⟩

lemma Angular.finite_law {b : ℝ → ℝ} (h : Angular d b) [IsFiniteMeasure (beta d b)] :
    CountLaw d b 0 := by
  have hh : PowerScale log 0 := by simpa using pure_log_scale 1 zero_le_one
  exact ⟨h,(finite_count h.second h.nonzero).scaling,
    hh.of_cmp (finite_log h.second h.nonzero)⟩

end P23081.V3

