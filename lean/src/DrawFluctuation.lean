import DrawShortfall
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

lemma weight_error (hd : δ ∈ Ioc 0 1) (Q : Measure R3) [IsProbabilityMeasure Q] (s : ℕ) :
    (∫ z, |sampleWeight δ s z-1| ∂initialLaw δ Q) ≤ 2*drawError δ s := by
  have hp := hd.1
  obtain ⟨hi,he⟩ := count_deviation hd Q
  obtain ⟨hm,hu⟩ := tupleMeanUpper hp s
  change Summable (fun n => countTerm δ s (fun _ => 1) n) at hm
  simp only [countTerm,mul_one] at hm hu
  obtain ⟨ht,hv⟩ := countObservable Q (by positivity : 0 ≤ (δ^2)⁻¹) (d := δ)
    (tupleCountNonneg δ s) hm
  let P := initialLaw δ Q
  have ht' : Integrable (sampleWeight δ s) P := ht
  have hb : (∫ z, sampleWeight δ s z ∂P) ≤ 1 := hv.trans_le hu
  have hj := (hi.const_mul (s:ℝ)).add (integrable_const (μ := P) ((s:ℝ)^2*δ^2))
  have hk := ht'.sub (integrable_const (1:ℝ))
  refine (integral_mono hk.abs (hk.add (hj.const_mul (2:ℝ))) ?_).trans ?_
  · intro z
    change |sampleWeight δ s z-1| ≤ sampleWeight δ s z-1 +
      2*(s*|δ^2*count z-1|+(s:ℝ)^2*δ^2)
    have hz : 1-sampleWeight δ s z ≤ s*|δ^2*count z-1|+(s:ℝ)^2*δ^2 := draw_bernoulli δ s z.1
    apply abs_le.mpr
    constructor
    · linarith
    · have : 0 ≤ (s:ℝ)*|δ^2*count z-1|+(s:ℝ)^2*δ^2 := by positivity
      linarith
  rw [integral_add' hk (hj.const_mul _),integral_const_mul,
    integral_add' (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_sub' ht' (integrable_const _)]
  simp [drawError]
  change (∫ z, |δ^2*count z-1| ∂P) ≤ _ at he
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg s : (0:ℝ) ≤ _)]

lemma weight_error_flow (hd : δ ∈ Ioc 0 1) (Q : Measure R3) [IsProbabilityMeasure Q]
    {F : Cloud → Cloud} (hf : Measurable F) (hn : ∀ᵐ z ∂initialLaw δ Q, (F z).1 = z.1)
    (s : ℕ) :
    (∫ z, |sampleWeight δ s z-1| ∂(initialLaw δ Q).map F) ≤ 2*drawError δ s := by
  rw [integral_map hf.aemeasurable ((sampleWeightMeas δ s).sub measurable_const).abs.aestronglyMeasurable]
  refine (integral_congr_ae ?_).trans_le (weight_error hd Q s)
  filter_upwards [hn] with z hz
  simp only [sampleWeight,hz]

end P23081.V3

