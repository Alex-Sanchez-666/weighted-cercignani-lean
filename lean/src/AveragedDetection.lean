import ReadoutSquareInt
import Detection
open MeasureTheory Real Filter Set
namespace P23081
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {Z Y : X → ℝ → ℝ} {m : ℝ → ℝ} {B e : ℝ}

theorem uniformSquare (hz : Measurable (Function.uncurry Z))
    (hs : ∀ᵐ t ∂μ, Integrable (fun x => Z x t ^ 2) P ∧ (∫ x, Z x t ^ 2 ∂P) ≤ B) :
    Integrable (Function.uncurry Z) (P.prod μ) ∧
    Integrable (Function.uncurry (fun x t => Z x t ^ 2)) (P.prod μ) := by
  have hm : Measurable (Function.uncurry (fun x t => Z x t ^ 2)) := hz.pow_const 2
  have hi : Integrable (Function.uncurry (fun x t => Z x t ^ 2)) (P.prod μ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨hs.mono fun _ ht => ht.1,?_⟩
    refine (integrable_const B).mono' hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [hs] with t ht
    simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
    rw [abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
    exact ht.2
  refine ⟨((integrable_const (1:ℝ)).add hi).mono' hz.aestronglyMeasurable ?_,hi⟩
  filter_upwards with z
  simp only [Pi.add_apply,Function.uncurry,Real.norm_eq_abs]
  nlinarith [sq_nonneg (|Z z.1 z.2|-1),sq_abs (Z z.1 z.2)]

theorem averageMiss (he : 0 < e)
    (hm : Integrable m μ) (hl : ∀ᵐ t ∂μ, e/2 ≤ m t)
    (hz : Measurable (Function.uncurry fun x t => Y x t-m t))
    (hs : ∀ᵐ t ∂μ, Integrable (fun x => (Y x t-m t)^2) P ∧ (∫ x, (Y x t-m t)^2 ∂P) ≤ B) :
    P.real {x | (∫ t, Y x t ∂μ) ≤ e/4} ≤ 16*B/e^2 := by
  obtain ⟨hi,hj⟩ := uniformSquare hz hs
  obtain ⟨hu,hv⟩ := timeAverageMSE hi hj (hs.mono fun t ht => ht.2)
  have ha : e/2 ≤ ∫ t, m t ∂μ := by
    simpa using integral_mono_ae (integrable_const (e/2)) hm hl
  have hh : (fun x => (∫ t, Y x t-m t ∂μ)^2) =ᵐ[P]
      fun x => ((∫ t, Y x t ∂μ) - ∫ t, m t ∂μ)^2 := by
    filter_upwards [hi.prod_right_ae] with x hx
    have ht : Integrable (Y x) μ := by
      convert hx.add hm using 1
      ext t
      simp [Function.uncurry]
    rw [integral_sub ht hm]
  exact missBound he ha (hu.congr hh) ((integral_congr_ae hh.symm).trans_le hv)
end P23081
