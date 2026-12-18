import LogSections
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν a s u c C : ℝ} {b F : ℝ → ℝ}

def restMass (d : ℕ) (b : ℝ → ℝ) (u : ℝ) :=
  ∫ θ in Ioc u (π/2), polarWeight d b θ

def restGate (s : ℝ) := 1+log (s*(π/2))

lemma NearLog.segments (ha : NearLog d b ν a u c C) (hs : u⁻¹ < s)
    (hc : ContinuousOn F (Icc s⁻¹ (π/2)))
    (hf : ∀ x ∈ largeAngles s, 0 ≤ F x ∧ F x ≤ restGate s) :
    c * segmentCost (nearPower ν a) F s u ≤ segmentCost (polarWeight d b) F s (π/2) ∧
    segmentCost (polarWeight d b) F s (π/2) ≤
      C * segmentCost (nearPower ν a) F s u + restGate s * restMass d b u := by
  obtain ⟨hi,he,hl⟩ := cutInterval ha.range hs
  have hp := zero_lt_one.trans hi
  have hu := ha.range.2.le.trans front_interval
  have hm := (near_int ν a ha.range hs).mul_continuousOn
    (hc.mono (Icc_subset_Icc_right hu)) isCompact_Icc
  have hn := hm.mono_set Ioc_subset_Icc_self
  have hv : IntegrableOn (polarWeight d b) (Icc s⁻¹ (π/2)) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr (ha.large_int hp)
  have hw := hv.mul_continuousOn hc isCompact_Icc
  have h₁ := hw.mono_set ((Ioc_subset_Ioc_right hu).trans Ioc_subset_Icc_self)
  have h₂ := hw.mono_set ((Ioc_subset_Ioc_left hl.le).trans Ioc_subset_Icc_self)
  have h₃ := hv.mono_set ((Ioc_subset_Ioc_left hl.le).trans Ioc_subset_Icc_self)
  have hlo : c * segmentCost (nearPower ν a) F s u ≤ segmentCost (polarWeight d b) F s u := by
    rw [segmentCost,segmentCost,← integral_const_mul]
    apply setIntegral_mono_on (hn.const_mul _) h₁ measurableSet_Ioc
    intro θ ht
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha.compare θ ⟨he.trans ht.1,ht.2⟩).1
      (hf θ (Ioc_subset_Ioc_right hu ht)).1
  have hhi : segmentCost (polarWeight d b) F s u ≤ C * segmentCost (nearPower ν a) F s u := by
    rw [segmentCost,segmentCost,← integral_const_mul]
    apply setIntegral_mono_on h₁ (hn.const_mul _) measurableSet_Ioc
    intro θ ht
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha.compare θ ⟨he.trans ht.1,ht.2⟩).2
      (hf θ (Ioc_subset_Ioc_right hu ht)).1
  have hsplit : segmentCost (polarWeight d b) F s (π/2) = segmentCost (polarWeight d b) F s u +
      ∫ θ in Ioc u (π/2), polarWeight d b θ * F θ := by
    rw [segmentCost,← Ioc_union_Ioc_eq_Ioc hl.le hu]
    exact setIntegral_union (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2)
      measurableSet_Ioc h₁ h₂
  have h₄ (θ) (ht : θ ∈ Ioc u (π/2)) := Ioc_subset_Ioc_left hl.le ht
  have h₅ (θ) (ht : θ ∈ Ioc u (π/2)) :=
    weight_pos ha.nonneg d (large_inside hp (h₄ θ ht))
  rw [hsplit]
  constructor
  · exact hlo.trans (le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioc
      fun θ ht => mul_nonneg (h₅ θ ht) (hf _ (h₄ θ ht)).1))
  apply add_le_add hhi
  rw [restMass,← integral_const_mul]
  apply setIntegral_mono_on h₂ (h₃.const_mul _) measurableSet_Ioc
  intro θ ht
  rw [mul_comm (restGate s)]
  exact mul_le_mul_of_nonneg_left (hf _ (h₄ θ ht)).2 (h₅ θ ht)

end P23081.V3

