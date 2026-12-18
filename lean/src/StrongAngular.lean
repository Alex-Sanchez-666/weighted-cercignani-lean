import AngularCriterion
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma unit_radial : Radial (fun _ => 1) := by
  refine ⟨⟨measurable_const,fun _ _ => zero_lt_one,1,le_rfl,?_⟩,
    fun _ _ => zero_lt_one, fun _ => ⟨1,fun _ _ _ => le_rfl⟩⟩
  intro x y _ _ _ _; simp

lemma easy_quotient {P : ℝ → ℝ} (h : Below (power 2) P) :
    Below (fun _ => 1) (quotientCost P) := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with R hR hr
  rw [quotientCost,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hr),one_mul]
  simpa [power] using hR

theorem Angular.strong {p : ℝ → ℝ} {γ H₀ : ℝ} (ha : Angular d p)
    (hg : -(d:ℝ) < γ) (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (product γ p) (fun _ => 1) ↔
    positiveRatio (K (beta d p) γ) := by
  rw [ha.exact_iff hg unit_radial h₀,ratio_iff]
  exact ⟨And.left,fun h => ⟨h,easy_quotient h⟩⟩

end P23081.V3

