import HardCenters
open MeasureTheory Real Set
namespace P23081
def noOverlap (d : ℝ) : Set Cloud := {z | z.2.1 ∈ allowed d z.1}

theorem noOverlapMeas (d : ℝ) : MeasurableSet (noOverlap d) := by
  rw [Sigma.instMeasurableSpace,MeasurableSpace.measurableSet_iInf]
  intro n
  exact measurable_fst (allowedMeas d n)

theorem preOverlap (d : ℝ) (n : ℕ) :
    (Sigma.mk n : Sector n → Cloud) ⁻¹' noOverlap d = allowed d n ×ˢ univ := by
  ext x
  exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩

instance freeFinite (a : ℝ) (n : ℕ) : IsFiniteMeasure (freeCenters a n) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem hardFinite {a : ℝ} (ha : 0 ≤ a) (d : ℝ) (n : ℕ) :
    IsFiniteMeasure (hardCenters a d n) :=
  Measure.smul_finite _ (ENNReal.inv_ne_top.mpr (acceptBounds ha d).1.ne')

theorem freeNormalized {a : ℝ} (ha : 0 ≤ a) :
    (∑' n, freeCenters a n univ) = 1 := by
  simpa [freeCenters] using poissonSum ha

theorem acceptProb (P : Measure R3) [IsProbabilityMeasure P] (a d : ℝ) :
    ensemble (freeCenters a) P (noOverlap d) = accept a d := by
  rw [ensemble,Measure.sum_apply _ (noOverlapMeas d)]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (sectorMeas n) (noOverlapMeas d),preOverlap,Measure.prod_prod,
    show sample P n univ = 1 from measure_univ,mul_one]

theorem hardConditioned (P : Measure R3) [IsProbabilityMeasure P] (a d : ℝ) :
    ensemble (hardCenters a d) P =
      (ensemble (freeCenters a) P (noOverlap d))⁻¹ •
      (ensemble (freeCenters a) P).restrict (noOverlap d) := by
  rw [acceptProb]
  unfold ensemble
  rw [Measure.restrict_sum _ (noOverlapMeas d)]
  ext s hs
  rw [Measure.smul_apply,Measure.sum_apply _ hs,Measure.sum_apply _ hs,smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Measure.restrict_map (sectorMeas n) (noOverlapMeas d),preOverlap,
    ← Measure.prod_restrict, Measure.restrict_univ, hardCenters,Measure.prod_smul_left,
    Measure.map_smul,Measure.smul_apply,smul_eq_mul]
end P23081
