import LogSegments
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν a s u c C : ℝ} {b : ℝ → ℝ}

def ModelBounds (c C R : ℝ) (X Y : ℝ → ℝ) :=
  ∀ᶠ s in atTop, c * X s ≤ Y s ∧ Y s ≤ C * X s + restGate s * R

lemma NearLog.count_bounds (ha : NearLog d b ν a u c C) :
    ModelBounds c C (restMass d b u) (modelCount ν a u) (countB (beta d b)) := by
  filter_upwards [eventually_gt_atTop u⁻¹] with s hs
  have hi := (cutInterval ha.range hs).1
  have hh := ha.segments (F:=fun _ => 1) hs continuousOn_const
    (fun _ _ => ⟨zero_le_one,le_add_of_nonneg_right
      (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hi.le front_interval))⟩)
  rw [modelCount_eq _ _ ha.range hs,ha.countB_int (zero_lt_one.trans hi)]
  simpa only [segmentCost,mul_one,largeAngles] using hh

lemma NearLog.sum_bounds (ha : NearLog d b ν a u c C) :
    ModelBounds c C (restMass d b u) (modelSum ν a u) (sumB (beta d b)) := by
  filter_upwards [eventually_gt_atTop u⁻¹] with s hs
  obtain ⟨hi,he,_⟩ := cutInterval ha.range hs
  have hp := zero_lt_one.trans hi
  rw [modelSum_eq _ _ ha.range hs,ha.sumB_int hp]
  apply ha.segments (F:=fun θ => log (s*θ)) hs
  · exact (continuous_const.mul continuous_id).continuousOn.log fun θ ht =>
      (mul_pos hp (he.trans_le ht.1)).ne'
  intro θ ht
  have hf := (inv_le_iff_one_le_mul₀' hp).mp ht.1.le
  exact ⟨Real.log_nonneg hf,(Real.log_le_log (zero_lt_one.trans_le hf)
    (mul_le_mul_of_nonneg_left ht.2 hp.le)).trans (le_add_of_nonneg_left zero_le_one)⟩

end P23081.V3

