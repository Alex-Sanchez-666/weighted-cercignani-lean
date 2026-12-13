import PoolingTransfer
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {X : Type*} [MeasurableSpace X] {P Q R : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {w : X → ℝ}

theorem weightedAC (hf : klDiv P Q ≠ ⊤) (hm : Measurable w) (hr : R = densityLaw Q w) :
    P ≪ R ↔ ∀ᵐ x ∂P, 0 < w x := by
  rw [hr,densityLaw,changeAC hm.ennreal_ofReal (klDiv_ne_top_iff.mp hf).1]
  simp only [ne_eq,ENNReal.ofReal_eq_zero,not_le]

theorem weightedLog (hf : klDiv P Q ≠ ⊤) (hm : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hr : R = densityLaw Q w) :
    llr R Q =ᵐ[P] fun x => log (w x) := by
  have he : R.rnDeriv Q =ᵐ[Q] fun x => ENNReal.ofReal (w x) := by
    rw [hr]; exact Measure.rnDeriv_withDensity _ hm.ennreal_ofReal
  filter_upwards [(klDiv_ne_top_iff.mp hf).1.ae_eq he] with x hx
  rw [llr,hx,ENNReal.toReal_ofReal (hn x)]

theorem weightedFinite (hf : klDiv P Q ≠ ⊤) (hm : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hr : R = densityLaw Q w) (ha : P ≪ R) :
    klDiv P R ≠ ⊤ ↔ Integrable (fun x => log (w x)) P := by
  have hb : R ≪ Q := by rw [hr]; exact withDensity_absolutelyContinuous _ _
  rw [changeFinite ha hb hf]
  exact integrable_congr (weightedLog hf hm hn hr)

theorem weightedKL (hf : klDiv P Q ≠ ⊤) (hm : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hr : R = densityLaw Q w) (hg : klDiv P R ≠ ⊤) :
    (klDiv P Q).toReal = (klDiv P R).toReal + ∫ x, log (w x) ∂P := by
  have hb : R ≪ Q := by rw [hr]; exact withDensity_absolutelyContinuous _ _
  have ha := (klDiv_ne_top_iff.mp hg).1
  rw [changeKL ha hb hf ((changeFinite ha hb hf).mp hg),
    integral_congr_ae (weightedLog hf hm hn hr)]
end P23081
