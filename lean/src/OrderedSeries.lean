import SliceEvent
open MeasureTheory Set Filter
namespace P23081
variable {s : ℕ} {w : Cloud → ENNReal} {d : ℝ}

noncomputable def factorialSeries (d : ℝ) (w : Cloud → ENNReal) (x : GasTuple s) :=
  ∑' n, poissonWeight (d^2)⁻¹ n * sliceMass w n x

theorem seriesMeas (hw : Measurable w) (d : ℝ) (s : ℕ) :
    Measurable (factorialSeries d w (s := s)) :=
  Measurable.ennreal_tsum fun n => (sliceMeas hw n).const_mul _

theorem orderedSeriesLaw (hd : 0 < d) (hw : Measurable w) (hs : ExchangeableWeight w) (s : ℕ) :
    orderedMeasure ((sectorVolume d).withDensity w) d s =
      volume.withDensity (factorialSeries d w) := by
  ext E hE
  rw [orderedEvent _ _ hE,lintegral_withDensity_eq_lintegral_mul _ hw (pickCostMeas d hE),
    sectorVolume,poissonCloud,lintegral_sum_measure,withDensity_apply _ hE]
  have hm := hw.mul (pickCostMeas d hE)
  simp_rw [lintegral_smul_measure,smul_eq_mul]
  simp_rw [Pi.mul_apply]
  simp_rw [lintegral_map hm (packSectorMeas _)]
  rw [skipEmptySectors _ s]
  · unfold factorialSeries
    rw [lintegral_tsum (fun n => ((sliceMeas hw n).const_mul _).aemeasurable)]
    apply tsum_congr
    intro n
    rw [lintegral_const_mul _ (sliceMeas hw n)]
    exact sliceSector hw hs hd n hE
  intro i hi
  haveI : IsEmpty (Fin s ↪ Fin i) := Fintype.card_eq_zero_iff.mp (by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,
      Nat.descFactorial_eq_zero_iff_lt.mpr hi])
  simp [pickCost,packSector]
end P23081
