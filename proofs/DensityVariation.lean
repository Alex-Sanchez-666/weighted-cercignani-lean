import CloudSelection
open MeasureTheory Real Set Filter
namespace P23081
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : X → ℝ}

theorem densityEvent (hn : ∀ x, 0 ≤ p x) (hi : Integrable p μ) {E : Set X} (hE : MeasurableSet E) :
    (densityLaw μ p).real E = ∫ x in E, p x ∂μ := by
  rw [Measure.real,densityLaw,withDensity_apply _ hE,← ofReal_integral_eq_lintegral_ofReal
    hi.integrableOn (Eventually.of_forall hn),ENNReal.toReal_ofReal (integral_nonneg hn)]

theorem densityVariation (hn : ∀ x, 0 ≤ p x) (hi : Integrable p μ)
    (hm : ∀ x, 0 ≤ q x) (hj : Integrable q μ) {E : Set X} (hE : MeasurableSet E) :
    |(densityLaw μ p).real E - (densityLaw μ q).real E| ≤ ∫ x, |p x-q x| ∂μ := by
  rw [densityEvent hn hi hE,densityEvent hm hj hE,← integral_sub hi.integrableOn hj.integrableOn]
  exact abs_integral_le_integral_abs.trans (setIntegral_le_integral (hi.sub hj).abs
    (Eventually.of_forall fun _ => abs_nonneg _))

theorem densityMassError (hi : Integrable p μ) (hj : Integrable q μ)
    (hu : (∫ x, q x ∂μ) = 1) {η : ℝ} (he : (∫ x, |p x-q x| ∂μ) ≤ η) :
    |(∫ x, p x ∂μ)-1| ≤ η := by
  rw [← hu,← integral_sub hi hj]
  exact abs_integral_le_integral_abs.trans he

theorem normalizedVariation (hn : ∀ x, 0 ≤ p x) (hi : Integrable p μ) (hj : Integrable q μ)
    (hu : (∫ x, q x ∂μ) = 1) {η : ℝ} (he : (∫ x, |p x-q x| ∂μ) ≤ η)
    (hs : η ≤ 1/2) :
    (∫ x, |p x/(∫ y, p y ∂μ)-q x| ∂μ) ≤ 2*η := by
  let m := ∫ y, p y ∂μ
  have ha : |m-1| ≤ η := densityMassError hi hj hu he
  have hp : 0 < m := by linarith [(abs_le.mp ha).1]
  have ht (x) : |p x/m-q x| ≤ |m⁻¹-1| *p x + |p x-q x| := by
    apply (abs_sub_le _ (p x) _).trans
    rw [show p x/m - p x = (m⁻¹-1)*p x by ring,abs_mul,abs_of_nonneg (hn x)]
  have hc := hi.const_mul |m⁻¹-1|
  refine (integral_mono ((hi.div_const m).sub hj).abs (hc.add (hi.sub hj).abs) ht).trans ?_
  rw [integral_add' hc (hi.sub hj).abs,integral_const_mul]
  have hv : |m⁻¹-1| *m ≤ η := by
    conv_lhs => rhs; rw [← abs_of_pos hp]
    rw [← abs_mul,sub_mul,inv_mul_cancel₀ hp.ne',one_mul,abs_sub_comm 1]
    exact ha
  exact (add_le_add hv he).trans (by linarith)
end P23081
