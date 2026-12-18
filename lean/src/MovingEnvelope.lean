import FreeEnvelope
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t L : ℝ} {f : GasField}

theorem CloudWindow.movingEnvelope (hw : CloudWindow h T e A B f)
    (hd : 0 < d) (ht : 0 ≤ t) (hl : 0 < L) (hb : ∀ v, perturb h e v ≤ L) :
    ∀ᵐ z ∂sectorVolume d, movingWeight f d t z ≤ freeEnvelope d t L z := by
  have hm : Measurable (movingWeight f d t) := (hw.startMeas d).comp (rewindMeas d t)
  have hu : Measurable (freeEnvelope d t L) :=
    ((particleSumMeas (freeSectionMeas t).log).add (countMeas.mul_const (log L))).exp.ennreal_ofReal.mul_const _
  rw [← (evolvePreserving hd ht).map_eq]
  apply (ae_map_iff (evolveAt d t).aemeasurable (measurableSet_le hm hu)).mpr
  filter_upwards [regularSectorAE hd,evolveLeftInverse hd ht] with z hr hi
  rw [movingWeight,Function.comp_apply,hi]
  by_cases hz : z ∈ noOverlap d
  · exact (hw.startEnvelope hl hb z d).trans
      (freeEnvelopePath hd ((evolveRegular hd hz hr ht).forget le_rfl) L)
  simp [startWeight,hz]

theorem sliceMonotone {w u : Cloud → ENNReal} (hd : 0 < d)
    (ha : ∀ᵐ z ∂sectorVolume d, w z ≤ u z) (s n : ℕ) :
    ∀ᵐ x : GasTuple s, sliceMass w n x ≤ sliceMass u n x := by
  have hh : ∀ᵐ z ∂(volume : Measure (GasTuple s)).prod (volume : Measure (GasTuple n)),
      joinWeight w z ≤ joinWeight u z :=
    (tupleSplitVolume (tupleOrder s n)).symm.quasiMeasurePreserving.ae
      ((sectorAEiff hd).mp ha (n+s))
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with x hx
  exact lintegral_mono_ae hx
end P23081
