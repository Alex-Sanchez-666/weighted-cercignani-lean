import KineticConstraint
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {γ : ℝ}

theorem Angular.cost_to_count (h : Angular d b) (γ : ℝ) :
    Below (K (beta d b) γ) (fun s => log s * A (beta d b) γ s) := by
  have hπ := Real.log_nonneg (one_le_two.trans (by linarith [front_interval] : (2:ℝ) ≤ π))
  refine ⟨3+2*log π,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (exp 1)] with s hs
  have hh := (exp_pos 1).trans_le hs
  have hu : 1 ≤ log s := by simpa using Real.log_le_log (exp_pos _) hs
  have hi : 1 ≤ s := Real.one_le_exp_iff.mpr zero_le_one |>.trans hs
  have hk := Real.log_le_log (by positivity : 0 < (1+s)*(π/2))
    (show (1+s)*(π/2) ≤ s*π by nlinarith [pi_pos])
  rw [Real.log_mul hh.ne' pi_pos.ne'] at hk
  have he : 1+2*log ((1+s)*(π/2)) ≤ (3+2*log π)*log s := by
    linarith [mul_le_mul_of_nonneg_left hu hπ]
  rw [K,A]
  calc
    _ ≤ (1+s)^γ * ((3+2*log π)*log s*H (beta d b) (1+s)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (h.log_ceiling (by linarith : 1 ≤ 1+s)).trans (mul_le_mul_of_nonneg_right he
        (positive_cost h.second h.nonzero (by linarith : 0 < 1+s)).1.le)
    _ = _ := by ring

theorem Angular.count_floor (h : Angular d b) (hc : positiveRatio (K (beta d b) γ)) :
    Below (fun s => s^2/log s) (A (beta d b) γ) := by
  obtain ⟨C,hC,hh⟩ := (ratio_iff.mp hc).trans (h.cost_to_count γ)
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_gt_atTop (1:ℝ)] with s hs hi
  rw [power,Real.rpow_two] at hs
  rw [div_le_iff₀ (Real.log_pos hi)]
  exact hs.trans_eq (by ring)

end P23081.V3

