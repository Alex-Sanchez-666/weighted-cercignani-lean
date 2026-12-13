import TupleSector
open MeasureTheory Real Set Filter
namespace P23081

theorem initialMarkedBound {d : ℝ} (hd : 0 < d) (Q : Measure R3) [IsProbabilityMeasure Q] (s : ℕ) :
    (∫⁻ y, ENNReal.ofReal (tupleWeight 0 y) ∂orderedMeasure (initialLaw d Q) d (s+1)) ≤
    ENNReal.ofReal ((s+1:ℕ):ℝ) * ∫⁻ x, ENNReal.ofReal (gasWeight 0 x) ∂maxwellLaw.prod Q := by
  rw [orderedIntegral _ _ (tupleWeightMeas (s+1) 0)
    (fun x => (Nat.cast_nonneg _).trans (tupleWeightLower x 0))]
  change (∫⁻ z, weightedMark d (s+1) z ∂Measure.sum (sectorLaw d Q)) ≤ _
  have hz : (∫⁻ z, weightedMark d (s+1) z ∂sectorLaw d Q 0) = 0 := by
    rw [sectorLaw,lintegral_map (markMeas d _) (sectorMeas _)]
    haveI : IsEmpty (Fin (s+1) ↪ Fin 0) := ⟨fun e => Fin.elim0 (e 0)⟩
    simp [weightedMark,cloudTupleWeight]
  rw [lintegral_sum_measure,tsum_eq_zero_add' ENNReal.summable,hz,zero_add]
  refine (ENNReal.tsum_le_tsum (markedSectorBound hd Q s)).trans ?_
  have hn (n : ℕ) : 0 ≤ countTerm d s (fun _ => 1) n :=
    mul_nonneg (probNnonneg _ _ _) (mul_nonneg (tupleCountNonneg _ _ _) zero_le_one)
  rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg hn (tupleMeanUpper hd s).1]
  exact mul_le_of_le_one_left (zero_le _) (by simpa using ENNReal.ofReal_le_ofReal (tupleMeanUpper hd s).2)

variable {h : R3 → ℝ} {T e A B t d : ℝ} {f : GasField}
theorem CloudWindow.initialTupleMoment (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (s : ℕ) :
    (∫⁻ y, ENNReal.ofReal (tupleWeight 0 y) ∂orderedMeasure (initialEnsemble h e d) d (s+1)) ≤
    ENNReal.ofReal (((s+1:ℕ):ℝ) * ∫ z, gasWeight 0 z*gasSection f 0 z) := by
  haveI := hw.prepared hp
  refine (initialMarkedBound hd (preparation (perturb h e)) s).trans ?_
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  have hn (x : GasState) : 0 ≤ gasSection f 0 x := hw.mild.nonneg 0 hz _ _
  rw [← hw.initialLaw hp,profileLaw,lintegral_withDensity_eq_lintegral_mul volume
    (show Measurable (gasSection f 0) from hw.mild.sectionMeas 0).ennreal_ofReal (weightMeas 0).ennreal_ofReal,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ofReal_integral_eq_lintegral_ofReal (hw.weightInt hz)
      (Eventually.of_forall fun x => mul_nonneg (zero_le_one.trans (weightOne 0 x)) (hn x))]
  apply le_of_eq
  congr 1
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,mul_comm (gasWeight 0 x),ENNReal.ofReal_mul (hn x)]
end P23081
