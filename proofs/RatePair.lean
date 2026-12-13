import FlightTotal
open MeasureTheory Real Set Filter
namespace P23081

structure RatePair (C : ℝ) (u : Bool → ENNReal) (a b : ℝ) : Prop where
  finite : ∀ j, u j ≠ ⊤
  signed : (u true).toReal - (u false).toReal = a
  bound : ∀ j, (u j).toReal ≤ C * b

theorem RatePair.sum {ι : Type} [Fintype ι] {C : ℝ} {u : ι → Bool → ENNReal} {a b : ι → ℝ}
    (h : ∀ i, RatePair C (u i) (a i) (b i)) :
    RatePair C (fun j => ∑ i, u i j) (∑ i, a i) (∑ i, b i) := by
  refine ⟨fun j => ENNReal.sum_ne_top.mpr (fun i _ => (h i).finite j),?_,?_⟩
  · rw [ENNReal.toReal_sum (fun i _ => (h i).finite true),
      ENNReal.toReal_sum (fun i _ => (h i).finite false),← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i).signed)
  intro j
  rw [ENNReal.toReal_sum (fun i _ => (h i).finite j),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (h i).bound j

theorem RatePair.integral {α : Type} [MeasurableSpace α] {μ : Measure α}
    {C : ℝ} {u : α → Bool → ENNReal} {a b : α → ℝ}
    (h : ∀ᵐ x ∂μ, RatePair C (u x) (a x) (b x))
    (hm : ∀ j, Measurable (fun x => u x j)) (hi : Integrable b μ) :
    RatePair C (fun j => ∫⁻ x, u x j ∂μ) (∫ x, a x ∂μ) (∫ x, b x ∂μ) := by
  have hf (j) : ∀ᵐ x ∂μ, u x j < ⊤ := h.mono fun _ hx => lt_top_iff_ne_top.mpr (hx.finite j)
  have hg (j) : Integrable (fun x => (u x j).toReal) μ :=
    (hi.const_mul C).mono' (hm j).ennreal_toReal.aestronglyMeasurable (h.mono fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      exact hx.bound j)
  have he (j) := integral_toReal (hm j).aemeasurable (hf j)
  refine ⟨fun j => ?_,?_,fun j => ?_⟩
  · exact (integrable_toReal_iff (hm j).aemeasurable (h.mono fun _ hx => hx.finite j)).mp (hg j)
  · rw [← he,← he,← integral_sub (hg true) (hg false)]
    exact integral_congr_ae (h.mono fun _ hx => hx.signed)
  rw [← he,← integral_const_mul]
  exact integral_mono_ae (hg j) (hi.const_mul C) (h.mono fun _ hx => hx.bound j)
end P23081
