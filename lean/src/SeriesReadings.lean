import SeriesExcess
import PhysicalTesting
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t θ η : ℝ} {f : GasField} {k r : ℕ}

theorem CloudWindow.firstSeriesInt (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : 0 ≤ t) :
    Measurable (firstSeries f d t) ∧ Integrable (firstSeries f d t) := by
  obtain ⟨hm,ho⟩ := hw.physicalDensity hp hd ht 1
  let E := MeasurableEquiv.funUnique (Fin 1) GasState
  have he : MeasurePreserving E.symm := (volume_preserving_funUnique (Fin 1) GasState).symm
  exact ⟨hm.comp E.symm.measurable,(he.integrable_comp_emb E.symm.measurableEmbedding).mpr ho.int⟩

theorem firstSeriesError (f : GasField) (d t : ℝ) :
    (∫ z, |firstSeries f d t z-gasSection f t z|) =
      ∫ x : GasTuple 1, |physicalSeries f d t x-tupleDensity f t x| := by
  let E := MeasurableEquiv.funUnique (Fin 1) GasState
  have he : MeasurePreserving E.symm := (volume_preserving_funUnique (Fin 1) GasState).symm
  rw [← he.integral_comp E.symm.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  rw [tupleDensity,Fin.prod_univ_one]
  rfl

theorem CloudWindow.closeFromOne (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : t ∈ Icc 0 T)
    (hc : (∫ x : GasTuple 1, |physicalSeries f d t x-tupleDensity f t x|) ≤ η) :
    DensityClose (gasSection f t) (firstSeries f d t) η := by
  obtain ⟨hm,hi⟩ := hw.firstSeriesInt hp hd ht.1
  exact ⟨hm,fun _ => ENNReal.toReal_nonneg,(hi.sub' (hw.sectionInt ht)).abs,
    (firstSeriesError f d t).le.trans hc⟩

noncomputable def excessBound (f : GasField) (d t : ℝ) (k r s : ℕ) :=
  s*excludedCoeff*d+(s:ℝ)^2*d^2 + 2*(finiteExcess f d t k s + 1/(2:ℝ)^r)

theorem CloudWindow.finiteTwo (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : t ∈ Icc 0 T) (hk : 2 ≤ d^2*((k:ℝ)-r))
    (hc : excessBound f d t k r 1 + excessBound f d t k r 2 ≤ 2*d^θ) :
    TwoCorrelations ((initialEnsemble h e d).map (fun z => evolve d z t)) f t d θ := by
  obtain ⟨hm,ho⟩ := hw.physicalDensity hp hd ht.1 2
  refine ⟨_,_,hw.seriesFirst hp hd ht.1,(hw.firstSeriesInt hp hd ht.1).2,ho,hm,?_⟩
  rw [firstSeriesError]
  exact (add_le_add (hw.finiteError hp hd ht hk 1)
    ((hw.restrictedErrorLe hp hd ht 2).trans (hw.finiteError hp hd ht hk 2))).trans hc
end P23081
