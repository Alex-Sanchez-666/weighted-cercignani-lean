import CutRecurrence
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b F : ℝ → ℝ}

lemma KickShape.vanish (h : KickShape F) {θ : ℝ} (ht : 0 < θ) :
    Tendsto (fun s : ℝ => F (s*θ) / s^2) atTop (𝓝 0) := by
  have hu := (tendsto_const_nhds (x:=3*θ)).div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => div_nonneg (h.nonneg _) (sq_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/θ)] with s hs hk
  have hh := h.large (s*θ) ((div_le_iff₀ ht).mp hk) 1 zero_lt_one
  change F (s*θ) / s^2 ≤ 3*θ / s
  norm_num at hh
  rw [div_le_div_iff₀ (by positivity) hs]
  linarith only [mul_le_mul_of_nonneg_right hh hs.le]

theorem KickShape.subquadratic (h : KickShape F) (ha : Angular d b) :
    Tendsto (fun s : ℝ => angularValue (beta d b) F s / s^2) atTop (𝓝 0) := by
  let g := fun s θ : ℝ => F (s*θ) / s^2
  have hm : ∀ᶠ s in atTop, AEStronglyMeasurable (g s) (beta d b) :=
    Eventually.of_forall fun s => ((h.integrable ha s).div_const _).aestronglyMeasurable
  have hu : ∀ᶠ s in atTop, ∀ᵐ θ ∂beta d b, ‖g s θ‖ ≤ θ^2 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    filter_upwards with θ
    unfold g
    rw [Real.norm_of_nonneg (div_nonneg (h.nonneg _) (sq_nonneg _)),
      div_le_iff₀ (by positivity),mul_comm (θ^2),← mul_pow]
    exact h.upper _
  have ht : ∀ᵐ θ ∂beta d b, Tendsto (fun s => g s θ) atTop (𝓝 0) :=
    (beta_ae d b).mono fun _ hx => h.vanish hx.1
  have hl := tendsto_integral_filter_of_dominated_convergence (F:=g)
    (f:=fun _ => 0) (fun θ => θ^2) hm hu ha.second ht
  simpa only [g,angularValue,integral_div,integral_zero] using hl

theorem Angular.vanish_count (h : Angular d b) :
    Tendsto (fun s : ℝ => H (beta d b) s / s^2) atTop (𝓝 0) := by
  simpa only [count_value] using count_shape.subquadratic h

theorem Angular.vanish_log (h : Angular d b) :
    Tendsto (fun s : ℝ => J (beta d b) s / s^2) atTop (𝓝 0) := by
  simpa only [log_value] using log_shape.subquadratic h

end P23081.V3

