import TupleProduct
import DensityInformation
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {T e A B t L : ℝ} {h : R3 → ℝ} {f : GasField}

theorem tupleWeightMeas (s : ℕ) (t : ℝ) : Measurable (tupleWeight t : GasTuple s → ℝ) :=
  Finset.measurable_sum _ fun i _ => (weightMeas t).comp (measurable_pi_apply i)

theorem CloudWindow.tupleMeas (hw : CloudWindow h T e A B f) (s : ℕ) (t : ℝ) :
    Measurable (tupleDensity f t : GasTuple s → ℝ) := by
  have hm : Measurable (gasSection f t) := hw.mild.sectionMeas t
  unfold tupleDensity
  fun_prop

theorem CloudWindow.tupleMoment (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (s : ℕ) :
    Integrable (fun x : GasTuple s => tupleWeight t x*tupleDensity f t x) := by
  have hm := (tupleWeightMeas s t).mul (hw.tupleMeas s t)
  refine ((tupleMajorInt s t).1.const_mul 2).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  have hn := le_trans (Nat.cast_nonneg s) (tupleWeightLower x t)
  have hp := hw.tuplePositive ht x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn hp.le)]
  have hs := le_mul_of_one_le_left (div_nonneg hn (by norm_num : (0:ℝ)≤2))
    (one_le_exp_iff.mpr (show 0 ≤ tupleWeight t x/32 by positivity))
  linarith [mul_le_mul_of_nonneg_right hs hp.le,hw.tupleTailWeighted ht x]

theorem CloudWindow.tupleLog (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x : GasTuple s) : -(gasLogConst*tupleWeight t x) ≤ log (tupleDensity f t x) := by
  rw [tupleDensity,log_prod _ _ (fun i _ => (show 0 < gasSection f t (x i) from
    hw.mild.strictPos hw.time hw.small ht _ _).ne'),tupleWeight,Finset.mul_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => (abs_le.mp (hw.logBound ht (x i))).1

theorem CloudWindow.tupleRatio (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (hl : 1 ≤ L) {x : GasTuple s} {u : ℝ} (hu : u ≤ L^s) (hx : tupleDensity f t x < u) :
    log (u/tupleDensity f t x) ≤ (1+log L+gasLogConst)*tupleWeight t x := by
  have hp := hw.tuplePositive ht x
  have he := log_le_log (hp.trans hx) hu
  rw [log_pow] at he
  rw [log_div (hp.trans hx).ne' hp.ne']
  have hs := tupleWeightLower x t
  linarith [hw.tupleLog ht x,mul_le_mul_of_nonneg_right hs (log_nonneg hl),Nat.cast_nonneg (α := ℝ) s]

theorem CloudWindow.tupleLaw (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (s : ℕ) :
    sample (profileLaw (gasSection f t)) s =
    densityLaw volume (tupleDensity f t : GasTuple s → ℝ) := by
  have hp : ∀ z, 0 < gasSection f t z := fun z => hw.mild.strictPos hw.time hw.small ht _ _
  rw [profileSample hp (hw.sectionInt ht)]
  simp_rw [expRatio hp]
  rfl
end P23081
