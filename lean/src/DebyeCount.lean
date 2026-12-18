import DebyeModel
import AngleIncrement
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a u c C : ℝ} {b : ℝ → ℝ}

theorem NearLog.debye_count (h : NearLog d b 0 (a-1) u c C) (ha : 0 < a) :
    Comparable (countB (beta d b)) (powLog 0 a) := by
  have hc := h.low
  have hC := h.high
  have ht := debye_limit ha h.range
  have hL : 0 < 1/a := by positivity
  constructor
  · refine ⟨C*(2*(1/a))+1,by positivity,?_⟩
    filter_upwards [eventually_gt_atTop u⁻¹,
      ht.eventually (gt_mem_nhds (by linarith : 1/a < 2*(1/a))),
      (debye_growth ha).eventually (eventually_ge_atTop (restMass d b u))] with s hs hx hy
    have hp := powLog_pos 0 a (cutInterval h.range hs).1
    have hz := (div_lt_iff₀ hp).mp hx
    linarith [h.count_top hs,mul_lt_mul_of_pos_left hz hC]
  refine ⟨(c*((1/a)/2))⁻¹,by positivity,?_⟩
  filter_upwards [h.count_bounds,eventually_gt_atTop (1:ℝ),
    ht.eventually (lt_mem_nhds (half_lt_self hL))] with s hs hr hx
  rw [le_inv_mul_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((lt_div_iff₀ (powLog_pos 0 a hr)).mp hx).le hc.le).trans hs.1

end P23081.V3

