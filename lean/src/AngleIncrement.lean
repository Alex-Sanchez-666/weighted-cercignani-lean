import LogQuadratic
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {a ν u s t c C : ℝ} {b : ℝ → ℝ}

lemma Angular.count_interval (ha : Angular d b) (hu : u ∈ Ioo (0:ℝ) 1) (hs : u⁻¹ < s) :
    countB (beta d b) s = (∫ θ in Ioc s⁻¹ u, polarWeight d b θ) + restMass d b u := by
  obtain ⟨hi,he,hl⟩ := cutInterval hu hs
  have hv := hu.2.le.trans front_interval
  have hp := zero_lt_one.trans hi
  have hj := ha.large_int hp
  rw [ha.countB_int hp,largeAngles,← Ioc_union_Ioc_eq_Ioc hl.le hv,restMass]
  exact setIntegral_union (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2)
    measurableSet_Ioc (hj.mono_set (Ioc_subset_Ioc_right hv))
      (hj.mono_set (Ioc_subset_Ioc_left hl.le))

lemma NearLog.count_top (ha : NearLog d b ν a u c C) (hs : u⁻¹ < s) :
    countB (beta d b) s ≤ C * modelCount ν a u s + restMass d b u := by
  obtain ⟨hi,he,hl⟩ := cutInterval ha.range hs
  have hj := ha.large_int (zero_lt_one.trans hi)
  have hm := (near_int ν a ha.range hs).mono_set Ioc_subset_Icc_self
  rw [ha.count_interval ha.range hs,modelCount_eq _ _ ha.range hs,segmentCost]
  simp only [mul_one,add_le_add_iff_right]
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hj.mono_set (Ioc_subset_Ioc_right
    (ha.range.2.le.trans front_interval))) (hm.const_mul _) measurableSet_Ioc
  intro θ ht
  exact (ha.compare θ ⟨he.trans ht.1,ht.2⟩).2

theorem NearLog.count_increment (ha : NearLog d b ν a u c C) (hs : u⁻¹ < s) :
    countB (beta d b) (2*s) - countB (beta d b) s ≤
      C * modelCount ν a s⁻¹ (2*s) := by
  obtain ⟨hi,he,hl⟩ := cutInterval ha.range hs
  have hp := zero_lt_one.trans hi
  have hk : NearLog d b ν a s⁻¹ c C :=
    ⟨ha.toAngular,⟨he,hl.trans ha.range.2⟩,ha.low,ha.high,
      fun θ ht => ha.compare θ (Ioc_subset_Ioc_right hl.le ht)⟩
  rw [sub_le_iff_le_add,ha.countB_int hp]
  exact hk.count_top (by rw [inv_inv]; linarith)

end P23081.V3

