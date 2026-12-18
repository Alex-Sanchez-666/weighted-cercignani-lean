import InverseLogIntegral
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {b : ℝ → ℝ} {s u : ℝ}

theorem NearLog.border_count (ha : NearLog d b 2 (-2) u 1 1) (hs : u⁻¹ < s) :
    H (beta d b) s = powLog 2 (-1) s + countB (beta d b) s := by
  obtain ⟨h₁,he,hl⟩ := cutInterval ha.range hs
  have hp := zero_lt_one.trans h₁
  have hu := hl.le.trans (ha.range.2.le.trans front_interval)
  have hi := count_shape.polar ha.toAngular s
  have h₂ := hi.mono_set (Ioc_subset_Ioc_right hu)
  have h₃ := hi.mono_set (large_inside hp)
  rw [← count_value,angular_field ha.toAngular,ha.countB_int hp]
  conv_lhs =>
    rw [show front = Ioc 0 s⁻¹ ∪ largeAngles s from (Ioc_union_Ioc_eq_Ioc he.le hu).symm,
      setIntegral_union (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2)
        (show MeasurableSet (largeAngles s) from measurableSet_Ioc) h₂ h₃]
  congr 1
  · have hk : powLog 2 (-1) s = s^2 * ∫ θ in Ioc 0 s⁻¹, invLogMoment θ := by
      rw [(invLog_integral ⟨he,hl.trans ha.range.2⟩).2,inv_inv,powLog,Real.rpow_two,
        Real.rpow_neg_one]
    rw [hk,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro θ ht
    have hm := ha.compare θ ⟨ht.1,ht.2.trans hl.le⟩
    have hb := le_antisymm hm.2 hm.1
    have ht' := ht.1
    have hg : (s*θ)^2 ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left ht.2 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at h
      nlinarith [show 0 ≤ s*θ by positivity]
    simp only [polarField,hb,countKick,min_eq_right hg,invLogMoment]; ring
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ ht
  have hh := (inv_le_iff_one_le_mul₀' hp).mp ht.1.le
  rw [polarField,countKick,min_eq_left (by nlinarith),mul_one]
end P23081.V3

