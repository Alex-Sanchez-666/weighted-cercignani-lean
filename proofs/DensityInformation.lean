import SampleEntropy
open MeasureTheory Real Set Filter
namespace P23081
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p b : X → ℝ}
noncomputable def densityLaw (μ : Measure X) (p : X → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (p x))

theorem densityProbability (hp : ∀ x, 0 ≤ p x) (hi : Integrable p μ) (he : (∫ x, p x ∂μ) = 1) :
    IsProbabilityMeasure (densityLaw μ p) := by
  constructor
  rw [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp),he,ENNReal.ofReal_one]

theorem densityInformation (hp : ∀ x, 0 ≤ p x) (hb : ∀ x, 0 < b x)
    (hm : Measurable p) (hn : Measurable b) [SigmaFinite (densityLaw μ b)]
    (hi : Integrable (fun x => p x*log (p x/b x)) μ) :
    let P := densityLaw μ p
    let Q := densityLaw μ b
    P ≪ Q ∧ Integrable (logRN P Q) P ∧ infoIntegral P Q = ∫ x, p x*log (p x/b x) ∂μ := by
  let P := densityLaw μ p
  let Q := densityLaw μ b
  let v := fun x => ENNReal.ofReal (p x/b x)
  have hv : Measurable v := (hm.div hn).ennreal_ofReal
  have he : P = Q.withDensity v := by
    unfold P Q densityLaw
    rw [← withDensity_mul μ hn.ennreal_ofReal hv]
    congr 1
    funext x
    simp only [Pi.mul_apply,v,← ENNReal.ofReal_mul (hb x).le,mul_div_cancel₀ _ (hb x).ne']
  have ha : P ≪ Q := he.symm ▸ withDensity_absolutelyContinuous Q v
  have hr : P.rnDeriv Q =ᵐ[P] v := by
    apply ha.ae_eq
    rw [he]
    exact Measure.rnDeriv_withDensity Q hv
  have hl : logRN P Q =ᵐ[P] fun x => log (p x/b x) := by
    filter_upwards [hr] with x hx
    rw [logRN,hx]
    exact congrArg log (ENNReal.toReal_ofReal (div_nonneg (hp x) (hb x).le))
  have hu : Integrable (fun x => log (p x/b x)) P := by
    apply (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [ENNReal.toReal_ofReal (hp _),smul_eq_mul] using hi
  refine ⟨ha,hu.congr hl.symm,(integral_congr_ae hl).trans ?_⟩
  unfold P densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]
end P23081
