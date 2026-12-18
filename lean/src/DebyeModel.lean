import LogQuadratic
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a u s : ℝ}

lemma debye_growth (ha : 0 < a) :
    Tendsto (powLog 0 a) atTop atTop := by
  unfold powLog
  simpa [Function.comp_def] using
    (tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop

lemma debye_slope (a : ℝ) (hs : 1 < s) :
    HasDerivAt (powLog 0 a) (a * growthRate 0 (a-1) s) s := by
  convert powLog_slope 0 a hs using 1
  simp only [logSpeed,growthRate,powLog,Real.rpow_zero,one_mul,zero_add,
    Real.rpow_sub (Real.log_pos hs),Real.rpow_one]
  ring

theorem debye_limit (ha : 0 < a) (hu : u ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun s => modelCount 0 (a-1) u s / powLog 0 a s) atTop (𝓝 (1/a)) := by
  refine slope_ratio_limit
    ((eventually_gt_atTop u⁻¹).mono (fun s hs => model_slope 0 (a-1) hu hs))
    ((eventually_gt_atTop (1:ℝ)).mono (fun s hs => debye_slope a hs))
    ((eventually_gt_atTop (1:ℝ)).mono (fun s hs => mul_pos ha (growthRate_pos 0 _ hs)))
    (debye_growth ha) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
  have hp := growthRate_pos 0 (a-1) hs
  field_simp

end P23081.V3

