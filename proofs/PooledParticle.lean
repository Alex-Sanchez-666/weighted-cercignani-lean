import OrdinaryBound
open MeasureTheory Real Set Filter
namespace P23081
variable {d : ℝ} {P : Measure Cloud} {q : GasState → ℝ}

theorem FirstIntensity.total (h : FirstIntensity d P q) (hi : Integrable q) :
    d^2*(∫ z, count z ∂P) = ∫ x, q x := by
  have he := (h (fun _ => 1) measurable_const (by simpa using hi)).2
  have hu : particleSum (fun _ => 1) = count := by funext z; simp [particleSum,count]
  simpa only [hu,mul_one] using he

theorem FirstIntensity.pooled (h : FirstIntensity d P q) (hi : Integrable q) (hn : ∀ z, 0 ≤ q z)
    (hd : 0 < d) {E : Set GasState} (hE : MeasurableSet E) :
    (profileLaw (normalizedOne q)).real E =
      (∫ z, particleSum (E.indicator (fun _ => 1)) z ∂P)/(∫ z, count z ∂P) := by
  have he : (fun z => q z*E.indicator (fun _ => (1:ℝ)) z) = E.indicator q := by
    funext z
    by_cases hz : z ∈ E <;> simp [hz]
  have ha := (h _ (measurable_const.indicator hE) (he.symm ▸ hi.indicator hE :
    Integrable (fun z => q z*E.indicator (fun _ => (1:ℝ)) z))).2
  rw [he,integral_indicator hE] at ha
  change (densityLaw volume (fun z => q z/(∫ x, q x))).real E = _
  rw [densityEvent (fun x => div_nonneg (hn x) (integral_nonneg (μ := volume) hn)) (hi.div_const _) hE,
    integral_div,← ha,← h.total hi,mul_div_mul_left _ _ (by positivity : d^2 ≠ 0)]
end P23081
