import PooledVariation
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {P : Measure Cloud} {d : ℝ} {p : GasTuple s → ℝ}

structure OrderedDensity (P : Measure Cloud) (d : ℝ) {s : ℕ} (p : GasTuple s → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  int : Integrable p
  law : orderedMeasure P d s = densityLaw volume p

theorem OrderedDensity.mass (h : OrderedDensity P d p) (hi : Integrable (sampleWeight d s) P) :
    (∫ z, sampleWeight d s z ∂P) = ∫ x, p x := by
  have hh := densityEvent h.nonneg h.int MeasurableSet.univ
  rw [h.law.symm,Measure.real,orderedMeasure,drawMeasureMass (sampleWeightMeas d s)
    (sampleWeightNonneg d s) hi (sampleEligible d s),
    ENNReal.toReal_ofReal (integral_nonneg (sampleWeightNonneg d s)),Measure.restrict_univ] at hh
  exact hh

theorem OrderedDensity.selectedEvent (h : OrderedDensity P d p) (hi : Integrable (sampleWeight d s) P)
    {E : Set (GasTuple s)} (hE : MeasurableSet E) :
    selected P (sampleWeight d s) (drawEvent E) = (pooledTuple p).real E := by
  have he := densityEvent h.nonneg h.int hE
  rw [← h.law,Measure.real,orderedMeasure,drawMeasureApply (sampleWeightMeas d s)
    (sampleWeightNonneg d s) hi hE,ENNReal.toReal_ofReal
      (integral_nonneg fun z => mul_nonneg (sampleWeightNonneg d s z) (drawBounds E z).1)] at he
  rw [selected,h.mass hi,he,pooledTuple,densityEvent
    (fun x => div_nonneg (h.nonneg x) (integral_nonneg (μ := volume) h.nonneg))
    (h.int.div_const _) hE,integral_div]

theorem OrderedDensity.realEvent (h : OrderedDensity P d p) (hi : Integrable (sampleWeight d s) P)
    {E : Set (GasTuple s)} (hE : MeasurableSet E) :
    (∫ x in E, p x) = ∫ z, (d^2)^s *
      ∑ i : Fin s ↪ Fin z.1, E.indicator (1 : GasTuple s → ℝ) (picked i z.2) ∂P := by
  have he := densityEvent h.nonneg h.int hE
  rw [← h.law,Measure.real,orderedMeasure,drawMeasureApply (sampleWeightMeas d s)
    (sampleWeightNonneg d s) hi hE,ENNReal.toReal_ofReal
      (integral_nonneg fun z => mul_nonneg (sampleWeightNonneg d s z) (drawBounds E z).1)] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards with z
  rw [sampleWeight,tupleCount,drawEvent,drawApply hE,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  have ha (i : Fin s ↪ Fin z.1) :
      E.indicator (1 : GasTuple s → ENNReal) (picked i z.2) =
      ENNReal.ofReal (E.indicator (1 : GasTuple s → ℝ) (picked i z.2)) := by
    by_cases hi : picked i z.2 ∈ E <;> simp [hi]
  have hb (i : Fin s ↪ Fin z.1) : 0 ≤ E.indicator (1 : GasTuple s → ℝ) (picked i z.2) :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  simp_rw [ha]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hb i),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hb i)]
  by_cases hn : s ≤ z.1
  · have hx : (z.1.descFactorial s : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
    field_simp
  · haveI : IsEmpty (Fin s ↪ Fin z.1) := Fintype.card_eq_zero_iff.mp (by
      rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)])
    simp
end P23081
