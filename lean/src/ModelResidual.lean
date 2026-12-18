import LogBoundaries
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {X Y P : ℝ → ℝ} {ν a c C R L : ℝ}

lemma powLog_pos (ν a : ℝ) {s : ℝ} (hs : 1 < s) : 0 < powLog ν a s := by
  have ht := zero_lt_one.trans hs
  have hl := Real.log_pos hs
  unfold powLog; positivity

lemma rest_negligible (hν : 0 < ν) (a R : ℝ) :
    Tendsto (fun s => restGate s * R / powLog ν a s) atTop (𝓝 0) := by
  have hi := (isLittleO_log_rpow_rpow_atTop (1-a) hν).tendsto_div_nhds_zero
  have hj := (tendsto_const_nhds (x:=1+log (π/2))).div_atTop (powLog_growth hν a)
  have hx := (hi.add hj).mul (tendsto_const_nhds (x:=R))
  rw [zero_add,zero_mul] at hx
  apply hx.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
  have hp := zero_lt_one.trans hs
  have hl := Real.log_pos hs
  rw [restGate,Real.log_mul hp.ne' (by positivity),Real.rpow_sub hl,Real.rpow_one,powLog]
  field_simp
  ring

lemma ModelBounds.equivalent (h : ModelBounds c C R X Y)
    (hc : 0 < c) (hC : 0 < C) (hν : 0 < ν) (hL : 0 < L)
    (ht : Tendsto (fun s => X s / powLog ν a s) atTop (𝓝 L)) :
    Comparable Y (powLog ν a) := by
  constructor
  · refine ⟨C*(2*L)+1,by positivity,?_⟩
    filter_upwards [h,eventually_gt_atTop (1:ℝ),
      ht.eventually (gt_mem_nhds (by linarith : L < 2*L)),
      (rest_negligible hν a R).eventually (gt_mem_nhds zero_lt_one)] with s hs hr hx hy
    have hp := powLog_pos ν a hr
    have hz := (div_lt_iff₀ hp).mp hx
    linarith [hs.2,(div_lt_iff₀ hp).mp hy,mul_lt_mul_of_pos_left hz hC]
  refine ⟨(c*(L/2))⁻¹,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ),
    ht.eventually (lt_mem_nhds (half_lt_self hL))] with s hs hr hx
  rw [le_inv_mul_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((lt_div_iff₀ (powLog_pos ν a hr)).mp hx).le hc.le).trans hs.1

lemma ModelBounds.exact (h : ModelBounds 1 1 R X Y)
    (hν : 0 < ν) (ht : Tendsto (fun s => X s / powLog ν a s) atTop (𝓝 L)) :
    Tendsto (fun s => Y s / powLog ν a s) atTop (𝓝 L) := by
  have hu := ht.add (rest_negligible hν a R)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hu ?_ ?_
  · filter_upwards [h,eventually_gt_atTop (1:ℝ)] with s hs hr
    exact div_le_div_of_nonneg_right (by simpa using hs.1) (powLog_pos ν a hr).le
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with s hs hr
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by simpa using hs.2) (powLog_pos ν a hr).le

end P23081.V3

