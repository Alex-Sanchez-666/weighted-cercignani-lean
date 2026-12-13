import SampleEntropy
open MeasureTheory Real Set Filter
namespace P23081
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p b W H : X → ℝ}
    {C K : ℝ}
structure WeightedSample (μ : Measure X) (p b W : X → ℝ) : Prop where
  pnonneg : ∀ x, 0 ≤ p x
  bpos : ∀ x, 0 < b x
  wone : ∀ x, 1 ≤ W x
  pInt : Integrable p μ
  bInt : Integrable b μ
  bMass : (∫ x, b x ∂μ) = 1
  wp : Integrable (fun x => W x*p x) μ
  wb : Integrable (fun x => W x*b x) μ
  moment : (∫ x, W x*p x ∂μ) ≤ ∫ x, W x*b x ∂μ

theorem WeightedSample.massLower (h : WeightedSample μ p b W)
    (he : (∫ x, |p x-b x| ∂μ) ≤ 1/2) : 1/2 ≤ ∫ x, p x ∂μ := by
  have hu := norm_integral_le_integral_norm (μ := μ) (fun x => p x-b x)
  simp only [Real.norm_eq_abs,integral_sub h.pInt h.bInt,h.bMass] at hu
  linarith [(abs_le.mp (hu.trans he)).1]

theorem WeightedSample.truncate (h : WeightedSample μ p b W)
    (hh : Integrable H μ) (hb : ∀ x, exp (W x/32)*(W x/2)*b x ≤ H x) (hk : 0 ≤ K) :
    (∫ x, W x*|p x-b x| ∂μ) ≤
    4*K*(∫ x, |p x-b x| ∂μ)+4*exp (-K/16)*(∫ x, H x ∂μ) := by
  have hu := (h.pInt.sub h.bInt).abs
  have hv := (h.wp.sub h.wb).add (hu.const_mul (4*K))
  have hi := hv.add (hh.const_mul (4*exp (-K/16)))
  have hn (x : X) := zero_le_one.trans (h.wone x)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (hn x) (abs_nonneg (p x-b x))) hi ?_).trans ?_
  · filter_upwards with x
    have he := weightedTruncation (m := H x) (div_nonneg (hn x) (by norm_num : (0:ℝ) ≤ 2))
      (h.pnonneg x) (h.bpos x).le hk (by rw [show W x/2/16 = W x/32 by ring]; exact hb x)
    simp only [Pi.add_apply,Pi.sub_apply]
    linarith
  rw [integral_add' hv (hh.const_mul _),integral_add' (h.wp.sub h.wb) (hu.const_mul _),
    integral_sub' h.wp h.wb,integral_const_mul,integral_const_mul]
  simp only [Pi.sub_apply]
  linarith [h.moment]

theorem WeightedSample.gap (h : WeightedSample μ p b W)
    (hc : 1 ≤ C) (hl : ∀ᵐ x ∂μ, b x < p x → log (p x/b x) ≤ C*W x) :
    Integrable (fun x => entropyGap (p x) (b x)) μ ∧
    (∫ x, entropyGap (p x) (b x) ∂μ) ≤ C*(∫ x, W x*|p x-b x| ∂μ) := by
  have hi : Integrable (fun x => W x*|p x-b x|) μ := by
    refine (h.wp.sub h.wb).abs.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply,← mul_sub,abs_mul,abs_of_nonneg (zero_le_one.trans (h.wone x))]
  have hm : AEStronglyMeasurable (fun x => entropyGap (p x) (b x)) μ := by
    have hp := h.pInt.aestronglyMeasurable.aemeasurable
    have hb := h.bInt.aestronglyMeasurable.aemeasurable
    exact ((hp.mul (hp.div hb).log).sub (hp.sub hb)).aestronglyMeasurable
  have hx : ∀ᵐ x ∂μ, ‖entropyGap (p x) (b x)‖ ≤ C*(W x*|p x-b x|) := by
    filter_upwards [hl] with x hz
    rw [Real.norm_eq_abs,abs_of_nonneg (gapNonneg (h.pnonneg x) (h.bpos x)),← mul_assoc]
    exact gapUpper (h.pnonneg x) (h.bpos x) (one_le_mul_of_one_le_of_one_le hc (h.wone x)) hz
  refine ⟨(hi.const_mul C).mono' hm hx,?_⟩
  have hu := norm_integral_le_of_norm_le (hi.const_mul C) hx
  rw [Real.norm_eq_abs,integral_const_mul] at hu
  exact (le_abs_self _).trans hu
end P23081
