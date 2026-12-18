import Detection
import GaussianTest
open MeasureTheory Set Real Filter Topology ProbabilityTheory
namespace P23081
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem bayesLower (P Q : Measure X) : 0 ≤ bayes P Q := by
  apply le_csInf
  · exact ⟨_,∅,MeasurableSet.empty,rfl⟩
  rintro _ ⟨s,_,rfl⟩
  positivity

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem bayesUpper {s : Set X} (hs : MeasurableSet s) :
    bayes P Q ≤ (P.real s + Q.real sᶜ)/2 := by
  apply csInf_le _ (show _ ∈ risks P Q from ⟨s,hs,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨u,_,rfl⟩
  positivity

theorem thresholdBayes {Y : X → ℝ} (hy : Measurable Y) {m B : ℝ} (hm : 0 < m)
    (hi : Integrable (fun x => Y x^2) P) (hj : Integrable (fun x => (Y x-m)^2) Q)
    (he : (∫ x, Y x^2 ∂P) ≤ B) (hf : (∫ x, (Y x-m)^2 ∂Q) ≤ B) :
    bayes P Q ≤ 4*B/m^2 := by
  let s := {x | m/2 < Y x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hy
  have h₁ : s ⊆ {x | (m/2)^2 ≤ Y x^2} := by
    intro x hx
    exact pow_le_pow_left₀ (by positivity : 0 ≤ m/2) (show m/2 < Y x from hx).le 2
  have h₂ : sᶜ ⊆ {x | (m/2)^2 ≤ (Y x-m)^2} := by
    intro x hx
    have : Y x ≤ m/2 := le_of_not_gt hx
    change (m/2)^2 ≤ (Y x-m)^2
    nlinarith
  have h₃ := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) h₁)
    (sq_nonneg (m/2))).trans ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => sq_nonneg (Y x)) hi _).trans he)
  have h₄ := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := Q) h₂)
    (sq_nonneg (m/2))).trans ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => sq_nonneg (Y x-m)) hj _).trans hf)
  refine (bayesUpper hs).trans ((le_div_iff₀ (by positivity : 0 < m^2)).mpr ?_)
  linarith

variable {ι : Type*} {l : Filter ι} {P₀ P₁ : ι → Measure X}
    [∀ i, IsProbabilityMeasure (P₀ i)] [∀ i, IsProbabilityMeasure (P₁ i)]

omit [∀ i, IsProbabilityMeasure (P₁ i)] in
theorem finiteBayesLimit {Z : ι → X → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hz : ∀ i, Measurable (Z i))
    (hi : ∀ i, Integrable (fun x => exp (Z i x)) (P₀ i))
    (he : ∀ i, ∀ A : Set X, MeasurableSet A →
      (P₁ i).real A = ∫ x in A, exp (Z i x) ∂P₀ i)
    (hw : ∀ f : ℝ → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
      Tendsto (fun i => ∫ x, f (Z i x) ∂P₀ i) l
        (𝓝 (∫ u, f (s*u-s^2/2) ∂gaussianReal 0 1))) :
    Tendsto (fun i => bayes (P₀ i) (P₁ i)) l (𝓝 (normalCDF (-s/2))) := by
  have ht := hw clipExp (by unfold clipExp; fun_prop) (fun x => by
    rw [abs_of_nonneg (by unfold clipExp; positivity)]
    exact min_le_left _ _)
  simp_rw [fun i => likelihoodBayes (hz i) (hi i) (he i)]
  rw [← gaussianTest hs]
  exact ht.div_const 2

theorem separatedBayesLimit {Y : ι → X → ℝ} {m B : ι → ℝ}
    (hy : ∀ i, Measurable (Y i)) (hm : ∀ᶠ i in l, 0 < m i)
    (hi : ∀ i, Integrable (fun x => Y i x^2) (P₀ i))
    (hj : ∀ i, Integrable (fun x => (Y i x-m i)^2) (P₁ i))
    (he : ∀ᶠ i in l, (∫ x, Y i x^2 ∂P₀ i) ≤ B i)
    (hf : ∀ᶠ i in l, (∫ x, (Y i x-m i)^2 ∂P₁ i) ≤ B i)
    (ht : Tendsto (fun i => B i / (m i)^2) l (𝓝 0)) :
    Tendsto (fun i => bayes (P₀ i) (P₁ i)) l (𝓝 0) := by
  have hu : Tendsto (fun i => 4*B i / (m i)^2) l (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_zero] using ht.const_mul 4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun i => bayesLower _ _
  filter_upwards [hm,he,hf] with i h₁ h₂ h₃
  exact thresholdBayes (hy i) h₁ (hi i) (hj i) h₂ h₃
end P23081
