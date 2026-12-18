import PolarStrip
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {I : Set ℝ} {g : ℝ → ℝ}

lemma strip_integrable (d : ℕ) (hI : I ⊆ front) (hi : MeasurableSet I) (hg : Measurable g)
    (hn : ∀ x ∈ I, 0 ≤ g x) {F : ℝ → ℝ} (hF : IntegrableOn (fun x => g x * F x) I) :
    Integrable F (beta d (strip d I g)) := by
  rw [polar_int_iff d (strip_meas d hi hg) (strip_nonneg d hn)]
  have he : (fun θ => polarWeight d (strip d I g) θ * F θ) =
      I.indicator (fun x => g x * F x) := by
    funext x
    rw [strip_polar d hI]
    by_cases hx : x ∈ I <;> simp [hx]
  rw [he]
  exact ((integrable_indicator_iff hi).mpr hF).integrableOn

lemma strip_integral (d : ℕ) (hI : I ⊆ front) (hi : MeasurableSet I) (hg : Measurable g)
    (hn : ∀ x ∈ I, 0 ≤ g x) (F : ℝ → ℝ) :
    (∫ θ, F θ ∂beta d (strip d I g)) = ∫ x in I, g x * F x := by
  rw [polar_int_eq d (strip_meas d hi hg) (strip_nonneg d hn)]
  have he : (fun θ => polarWeight d (strip d I g) θ * F θ) =
      I.indicator (fun x => g x * F x) := by
    funext x
    rw [strip_polar d hI]
    by_cases hx : x ∈ I <;> simp [hx]
  rw [he,setIntegral_indicator hi,inter_eq_self_of_subset_right hI]

end P23081.V3

