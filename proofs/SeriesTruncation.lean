import SeriesSplit
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField} {k r : ℕ}

theorem CloudWindow.seriesFiniteAE (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : 0 ≤ t) (s : ℕ) :
    ∀ᵐ x : GasTuple s, factorialSeries d (movingWeight f d t) x < ⊤ := by
  have hi := (hw.movingMass hp hd t s).1
  rw [hw.physicalLaw hp hd ht] at hi
  change Integrable (sampleWeight d s) ((sectorVolume d).withDensity (movingWeight f d t)) at hi
  have hm : Measurable (movingWeight f d t) := (hw.startMeas d).comp (rewindMeas d t)
  apply ae_lt_top (seriesMeas hm d s)
  have he := orderedSeriesLaw hd hm (movingSymmetric hd f t) s
  have hh := congrArg (fun μ : Measure (GasTuple s) => μ univ) he
  dsimp only at hh
  rw [orderedMeasure,drawMeasureMass (sampleWeightMeas d s) (sampleWeightNonneg d s) hi
    (sampleEligible d s),withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
  rw [← hh]
  exact ENNReal.ofReal_ne_top

noncomputable def truncatedSeries (f : GasField) (d t : ℝ) (k : ℕ) {s : ℕ} (x : GasTuple s) :=
  (finiteSeries d (movingWeight f d t) k x).toReal

theorem CloudWindow.truncationError (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : 0 ≤ t) (hk : 2 ≤ d^2*((k:ℝ)-r)) (s : ℕ) :
    Integrable (truncatedSeries f d t k (s := s)) ∧
    (∫ x : GasTuple s, |physicalSeries f d t x - truncatedSeries f d t k x|) ≤ 1 / (2:ℝ)^r := by
  let w := movingWeight f d t
  let q := fun x : GasTuple s => (factorialSeries d ((bigSector s k).indicator w) x).toReal
  have he : ∀ᵐ x : GasTuple s, physicalSeries f d t x = truncatedSeries f d t k x + q x := by
    filter_upwards [hw.seriesFiniteAE hp hd ht s] with x hx
    change (factorialSeries d w x).toReal = _
    rw [splitSeries d w k x] at hx ⊢
    exact ENNReal.toReal_add (ne_top_of_le_ne_top hx.ne le_self_add)
      (ne_top_of_le_ne_top hx.ne le_add_self)
  obtain ⟨hi,hb⟩ := hw.tailMass hp hd ht hk s
  constructor
  · exact ((hw.physicalDensity hp hd ht s).2.int.sub' hi).congr
      (he.mono fun x hx => by change physicalSeries f d t x - q x = _; rw [hx,add_sub_cancel_right])
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hb
  filter_upwards [he] with x hx
  change |physicalSeries f d t x - truncatedSeries f d t k x| = q x
  rw [hx,add_sub_cancel_left,abs_of_nonneg ENNReal.toReal_nonneg]
end P23081
