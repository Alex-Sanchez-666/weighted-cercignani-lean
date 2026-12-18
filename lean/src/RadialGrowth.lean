import InnerGrowth
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {Λ b : ℝ → ℝ} {γ r : ℝ}

lemma RadialFactor.actual (h : RadialFactor d γ Λ) (hb : Angular d b) :
    AngularFamily d (scaleAngles b (factorRatio Λ γ)) :=
  hb.scale_angles h.ratio_meas fun _ hr => h.ratio_pos hr

lemma RadialFactor.cost (h : RadialFactor d γ Λ) (hb : Angular d b) (hr : 0 < r) :
    rawK d (scaleAngles b (factorRatio Λ γ)) γ r = Λ r * J (beta d b) r := by
  rw [rawK,J,J,hb.scale_value (h.ratio_pos hr),factorRatio]
  field_simp

lemma RadialFactor.price (h : RadialFactor d γ Λ) (hb : Angular d b) :
    RayCmp (rawK d (scaleAngles b (factorRatio Λ γ)) γ) (rawK d (fun _ => b) γ) := by
  obtain ⟨⟨C,hC,hc⟩,⟨D,hD,hd⟩⟩ := h.large
  have he (r : ℝ) (hr : 1 ≤ r) : 0 ≤ J (beta d b) r :=
    integral_nonneg (fun _ => Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  constructor
  · refine ⟨C,hC,fun r hr => ?_⟩
    rw [h.cost hb (zero_lt_one.trans_le hr),rawK,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc _ hr) (he r hr)
  refine ⟨D,hD,fun r hr => ?_⟩
  rw [h.cost hb (zero_lt_one.trans_le hr),rawK,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd _ hr) (he r hr)
end P23081.V3

