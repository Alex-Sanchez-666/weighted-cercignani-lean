import ModelResidual
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {ν a u c C : ℝ}

theorem NearLog.orders (ha : NearLog d b ν a u c C) (hν : 0 < ν) :
    Comparable (countB (beta d b)) (powLog ν a) ∧
    Comparable (sumB (beta d b)) (powLog ν a) :=
  ⟨ha.count_bounds.equivalent ha.low ha.high hν (by positivity) (model_count_limit hν a ha.range),
    ha.sum_bounds.equivalent ha.low ha.high hν (by positivity) (model_sum_limit hν a ha.range)⟩

theorem NearLog.exact_limits (ha : NearLog d b ν a u 1 1) (hν : 0 < ν) :
    Tendsto (fun s => countB (beta d b) s / powLog ν a s) atTop (𝓝 (1/ν)) ∧
    Tendsto (fun s => sumB (beta d b) s / powLog ν a s) atTop (𝓝 (1/ν/ν)) :=
  ⟨ha.count_bounds.exact hν (model_count_limit hν a ha.range),
    ha.sum_bounds.exact hν (model_sum_limit hν a ha.range)⟩

theorem powLog_double (ν a : ℝ) :
    Tendsto (fun s => powLog ν a (2*s) / powLog ν a s) atTop (𝓝 (2^ν)) := by
  have hi := (tendsto_const_nhds (x:=log 2)).div_atTop Real.tendsto_log_atTop
  have hh := hi.add (tendsto_const_nhds (x:=(1:ℝ)))
  rw [zero_add] at hh
  have hv : ContinuousAt (fun x : ℝ => x^a) 1 := continuousAt_id.rpow_const (Or.inl one_ne_zero)
  have hx := (tendsto_const_nhds (x:=(2:ℝ)^ν)).mul (hv.tendsto.comp hh)
  rw [Real.one_rpow,mul_one] at hx
  apply hx.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
  have hp := zero_lt_one.trans hs
  have hl := Real.log_pos hs
  have hm := Real.log_nonneg (show (1:ℝ) ≤ 2*s by linarith)
  simp only [comp_apply]
  rw [powLog,powLog,Real.mul_rpow (by norm_num) hp.le,
    mul_div_mul_comm,mul_div_cancel_right₀ _ (by positivity),← Real.div_rpow hm hl.le,
    Real.log_mul (by norm_num) hp.ne',add_div,div_self hl.ne']

end P23081.V3

