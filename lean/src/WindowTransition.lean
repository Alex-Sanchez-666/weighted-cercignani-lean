import WindowExamples
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {χ : ℝ → ℝ} {H₀ γ p a M : ℝ}

theorem Window.transitions (h : Window d 1 1 χ) (k : Window d 1 2 χ) (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (coupled 1 (windowB d 1 1 χ)) (fun _ => 1) ∧
    ¬ Controls {f : Density d | Gas H₀ f} (coupled 1 (windowB d 1 2 χ)) (fun _ => 1) := by
  have hg : -(d:ℝ) < 1 := (neg_nonpos.mpr (Nat.cast_nonneg _)).trans_lt zero_lt_one
  rw [h.strong hg h₀,k.strong hg h₀]
  norm_num [wpCritical]

theorem Window.singular_step (h : Window d 1 2 χ) (v : Vel d)
    {r : ℝ} (hr : 0 < r) (k σ : Dir d) (ht : χ ((1+r)^2 * arc (k,σ)) ≠ 0) :
    ‖(state v r σ).2 - (state v r k).2‖ ≤ r/(2*(1+r)^2) := by
  have hi : (1+r)^2 * arc (k,σ) < 1 := lt_of_not_ge fun hh => ht (h.stop _ hh)
  rw [impact_sin _ hr.le]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sin_le (div_nonneg (arc_range k σ).1 (by norm_num))) hr.le)
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hi.le hr.le]

theorem narrow_step_limit : Tendsto (fun r : ℝ => r/(2*(1+r)^2)) atTop (𝓝 0) := by
  have hl : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    change 0 ≤ r/(2*(1+r)^2)
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change r/(2*(1+r)^2) ≤ r⁻¹
  rw [← one_div,div_le_div_iff₀ (by positivity) hr]
  nlinarith

theorem Window.order_one (h : Window d 1 p χ) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (ha : 0 < a) (hM : moment a 1 (maxwell (d:=d)) < ENNReal.ofReal M) :
    Controls {f : Density d | expGas H₀ a 1 M f} (coupled γ (windowB d 1 p χ))
      (fun _ => 1) ↔ min 1 (max (1/2) p) ≤ γ := by
  have hh : (fun _ : ℝ => (1:ℝ)) = bracket 0 := by ext x; simp [bracket]
  rw [hh,h.wp_exp_power hg h₀ ha zero_lt_one (by norm_num) (by norm_num) hM,sub_nonneg]
  norm_num [wpIndex,show (1:ℝ)-1/2 = 1/2 by ring]

end P23081.V3

