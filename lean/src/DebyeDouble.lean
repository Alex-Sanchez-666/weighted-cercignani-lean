import DebyeCount
import DyadicLog
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a u c C : ℝ} {b : ℝ → ℝ}

theorem NearLog.debye_delta (h : NearLog d b 0 (a-1) u c C) :
    Below (fun s => countB (beta d b) (2*s) - countB (beta d b) s) (powLog 0 (a-1)) := by
  have hC := h.high
  refine ⟨C * 2^|a-1|,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop u⁻¹,eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with s hs hi hl
  have hh := (h.count_increment hs).trans
    (mul_le_mul_of_nonneg_left (dyadic_model (a-1) hi hl) hC.le)
  simpa only [powLog,Real.rpow_zero,one_mul,mul_assoc] using hh

theorem NearLog.debye_double (h : NearLog d b 0 (a-1) u c C) (ha : 0 < a) :
    ∀ᶠ s in atTop, 0 < countB (beta d b) s ∧
      countB (beta d b) s ≤ countB (beta d b) (2*s) ∧
      countB (beta d b) (2*s) ≤ 2 * countB (beta d b) s := by
  obtain ⟨k,hk,h₁⟩ := h.debye_delta
  obtain ⟨l,hl,h₂⟩ := (h.debye_count ha).2
  filter_upwards [h₁,h₂,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (l*k))] with s he hx hs hu
  have hp := log_pos hs
  have hm := lt_of_lt_of_le (powLog_pos 0 a hs) hx
  refine ⟨pos_of_mul_pos_right hm hl.le,h.cut_order (by linarith),?_⟩
  have hh : l * (k * powLog 0 (a-1) s) ≤ powLog 0 a s := by
    simp only [powLog,Real.rpow_zero,one_mul,Real.rpow_sub hp,Real.rpow_one]
    rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ hp,mul_comm (l*k)]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hd := ((mul_le_mul_of_nonneg_left he hl.le).trans hh).trans hx
  linarith only [le_of_mul_le_mul_left hd hl]

end P23081.V3

