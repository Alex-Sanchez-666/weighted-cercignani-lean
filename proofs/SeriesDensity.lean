import OrderedSeries
import OrderedDensity
open MeasureTheory Set Filter
namespace P23081
variable {s : ℕ} {w : Cloud → ENNReal} {d : ℝ}

theorem orderedSeriesDensity (hd : 0 < d) (hw : Measurable w) (hs : ExchangeableWeight w)
    (hi : Integrable (sampleWeight d s) ((sectorVolume d).withDensity w)) :
    OrderedDensity ((sectorVolume d).withDensity w) d
      (fun x : GasTuple s => (factorialSeries d w x).toReal) := by
  have he := orderedSeriesLaw hd hw hs s
  have hf : (∫⁻ x : GasTuple s, factorialSeries d w x) ≠ ⊤ := by
    have hh := congrArg (fun μ : Measure (GasTuple s) => μ univ) he
    dsimp only at hh
    rw [orderedMeasure,drawMeasureMass (sampleWeightMeas d s) (sampleWeightNonneg d s) hi
      (sampleEligible d s),withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
    rw [← hh]
    exact ENNReal.ofReal_ne_top
  have hm := seriesMeas hw d s
  refine ⟨fun _ => ENNReal.toReal_nonneg,integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,?_⟩
  rw [he]
  apply withDensity_congr_ae
  filter_upwards [ae_lt_top hm hf] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm
end P23081
