import Bayes
open MeasureTheory Set Real Filter
namespace P23081
variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
  {P : Measure X} [IsProbabilityMeasure P] {μ : Measure T} [IsProbabilityMeasure μ]

theorem mseExpand {Y : X → ℝ} (hi : Integrable Y P) (hj : Integrable (fun x => Y x ^ 2) P)
    (m : ℝ) : (∫ x, (Y x-m)^2 ∂P) =
    (∫ x, Y x^2 ∂P) - 2*m*(∫ x, Y x ∂P) + m^2 := by
  simp_rw [show ∀ x, (Y x-m)^2 = Y x^2 - 2*m*Y x + m^2 by intro x; ring]
  rw [integral_add (show Integrable (fun x => Y x^2 - 2*m*Y x) P from hj.sub (hi.const_mul (2*m))) (integrable_const _),
    integral_sub hj (hi.const_mul _),integral_const_mul,integral_const]
  simp

theorem mseMoments {Y : X → ℝ} (hi : Integrable Y P) (hj : Integrable (fun x => Y x ^ 2) P)
    {m d a b η D : ℝ} (hd : 0 ≤ d) (hd' : d ≤ η) (ha : a ≤ 3) (hm : |m| ≤ 1)
    (he : (∫ x, Y x ^ 2 ∂P) = d*a + b)
    (h₁ : |(∫ x, Y x ∂P)-m| ≤ 2*η) (h₂ : |b-m^2| ≤ 2*η+D) :
    (∫ x, (Y x-m)^2 ∂P) ≤ 9*η+D := by
  have ht := mul_le_mul hm h₁ (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at ht
  rw [mseExpand hi hj,he]
  nlinarith [(abs_le.mp ht).1,(abs_le.mp h₂).2,mul_le_mul_of_nonneg_left ha hd]

theorem meanSquareJensen {Y : X → ℝ} (hi : Integrable Y P)
    (hj : Integrable (fun x => Y x ^ 2) P) :
    (∫ x, Y x ∂P)^2 ≤ ∫ x, Y x^2 ∂P := by
  have h := integral_nonneg (μ := P) (fun x => sq_nonneg (Y x-(∫ y, Y y ∂P)))
  rw [mseExpand hi hj] at h
  nlinarith

theorem timeAverageMSE {Z : X → T → ℝ} {B : ℝ}
    (hi : Integrable (Function.uncurry Z) (P.prod μ))
    (hj : Integrable (Function.uncurry (fun x t => Z x t ^ 2)) (P.prod μ))
    (h : ∀ᵐ t ∂μ, (∫ x, Z x t^2 ∂P) ≤ B) :
    Integrable (fun x => (∫ t, Z x t ∂μ)^2) P ∧ (∫ x, (∫ t, Z x t ∂μ)^2 ∂P) ≤ B := by
  have he : ∀ᵐ x ∂P, (∫ t, Z x t ∂μ)^2 ≤ ∫ t, Z x t ^ 2 ∂μ := by
    filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with x hx hy
    exact meanSquareJensen hx hy
  have hk : Integrable (fun x => (∫ t, Z x t ∂μ)^2) P := by
    apply hj.integral_prod_left.mono'
    · exact hi.integral_prod_left.aestronglyMeasurable.pow _
    filter_upwards [he] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hk,(integral_mono_ae hk hj.integral_prod_left he).trans ?_⟩
  simp only [Function.uncurry_apply_pair]
  rw [integral_integral_swap hj]
  simpa using integral_mono_ae hj.integral_prod_right (integrable_const B) h
end P23081
