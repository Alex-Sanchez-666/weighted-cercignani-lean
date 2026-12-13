import PickSector
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {E : Set (GasTuple s)} {d : ℝ}

theorem skipEmptySectors (u : ℕ → ENNReal) (k : ℕ) (hu : ∀ i < k, u i = 0) :
    ∑' i, u i = ∑' i, u (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (fun i hi => hu i (by omega)),tsum_eq_zero_add' ENNReal.summable,
      Nat.zero_add,hu k (by omega),zero_add]
    exact tsum_congr fun i => congrArg u (by omega)

theorem poissonPickBound (P : Measure GasState) [IsProbabilityMeasure P]
    (hd : 0 < d) (hE : MeasurableSet E) :
    (∫⁻ z in noOverlap d, pickCost d E z ∂poissonCloud (d^2)⁻¹ P) ≤
      sample P s (E ∩ separatedTuples d s) * poissonCloud (d^2)⁻¹ P (noOverlap d) := by
  rw [poissonCloud,← lintegral_indicator (noOverlapMeas d),lintegral_sum_measure,
    Measure.sum_apply _ (noOverlapMeas d),← ENNReal.tsum_mul_left]
  simp_rw [lintegral_smul_measure,Measure.smul_apply,smul_eq_mul,
    lintegral_indicator (noOverlapMeas d),setLIntegral_map (noOverlapMeas d)
      (pickCostMeas d hE) (packSectorMeas _),Measure.map_apply (packSectorMeas _) (noOverlapMeas d)]
  rw [skipEmptySectors _ s]
  · exact ENNReal.tsum_le_tsum (pickSector P hd hE)
  intro i hi
  haveI : IsEmpty (Fin s ↪ Fin i) := Fintype.card_eq_zero_iff.mp (by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,
      Nat.descFactorial_eq_zero_iff_lt.mpr hi])
  simp [pickCost,packSector]

theorem initialOrderedBound (Q : Measure R3) [IsProbabilityMeasure Q] (hd : 0 < d) (s : ℕ) :
    orderedMeasure (initialLaw d Q) d s ≤
      (sample (maxwellLaw.prod Q) s).restrict (separatedTuples d s) := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [orderedEvent _ _ hE,initialLaw,hardConditioned,← poissonSplit,lintegral_smul_measure,
    smul_eq_mul,Measure.restrict_apply hE]
  refine (mul_le_mul_left' (poissonPickBound (maxwellLaw.prod Q) hd hE) _).trans ?_
  rw [poissonSplit,acceptProb,mul_left_comm]
  have hb := acceptBounds (by positivity : 0 ≤ (d^2)⁻¹) d
  rw [ENNReal.inv_mul_cancel hb.1.ne' (ne_of_lt (hb.2.trans_lt ENNReal.one_lt_top)),mul_one]
end P23081
