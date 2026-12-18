import StableSampling
open MeasureTheory Real Set Filter
namespace P23081

structure PairedSeries (u v : ℕ → ℝ) (a b : ℝ) : Prop where
  signed : HasSum u a
  major : HasSum v b
  bound : ∀ k, |u k| ≤ v k

theorem PairedSeries.sum {ι : Type*} {u v : ι → ℕ → ℝ} {a b : ι → ℝ}
    {S : Finset ι} (h : ∀ i ∈ S, PairedSeries (u i) (v i) (a i) (b i)) :
    PairedSeries (fun k => ∑ i ∈ S, u i k) (fun k => ∑ i ∈ S, v i k)
      (∑ i ∈ S, a i) (∑ i ∈ S, b i) :=
  ⟨hasSum_sum fun i hi => (h i hi).signed,hasSum_sum fun i hi => (h i hi).major,
    fun k => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi => (h i hi).bound k)⟩

theorem PairedSeries.integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : ℕ → X → ℝ} {a b : X → ℝ}
    (h : ∀ᵐ x ∂μ, PairedSeries (fun k => u k x) (fun k => v k x) (a x) (b x))
    (hu : ∀ k, Measurable (u k)) (hv : ∀ k, Measurable (v k)) (hi : Integrable b μ) :
    PairedSeries (fun k => ∫ x, u k x ∂μ) (fun k => ∫ x, v k x ∂μ)
      (∫ x, a x ∂μ) (∫ x, b x ∂μ) := by
  have hn : ∀ᵐ x ∂μ, ∀ k, 0 ≤ v k x :=
    h.mono fun x hx k => (abs_nonneg _).trans (hx.bound k)
  have hs : ∀ᵐ x ∂μ, Summable (fun k => v k x) := h.mono fun _ hx => hx.major.summable
  have hj : Integrable (fun x => ∑' k, v k x) μ :=
    hi.congr (h.mono fun _ hx => hx.major.tsum_eq.symm)
  refine ⟨hasSum_integral_of_dominated_convergence v (fun k => (hu k).aestronglyMeasurable)
    (fun k => h.mono fun x hx => by rw [Real.norm_eq_abs]; exact hx.bound k)
    hs hj (h.mono fun _ hx => hx.signed),
    hasSum_integral_of_dominated_convergence v (fun k => (hv k).aestronglyMeasurable)
    (fun k => hn.mono fun x hx => by rw [Real.norm_eq_abs,abs_of_nonneg (hx k)])
    hs hj (h.mono fun _ hx => hx.major),?_⟩
  intro k
  have hk : Integrable (v k) μ := by
    refine hj.mono' (hv k).aestronglyMeasurable ?_
    filter_upwards [hn,hs] with x hx hsx
    rw [Real.norm_eq_abs,abs_of_nonneg (hx k)]
    exact hsx.le_tsum k (fun i _ => hx i)
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hk (h.mono fun _ hx => hx.bound k))
end P23081
