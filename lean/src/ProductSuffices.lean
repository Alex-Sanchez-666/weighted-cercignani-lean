import FamilySuffices
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ η a : ℝ} {b W : ℝ → ℝ}

lemma Below.quotient {P Q : ℝ → ℝ} (h : Below P Q) :
    Below (quotientCost P) (quotientCost Q) := by
  obtain ⟨c,hc,hu⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [hu] with r hr
  rw [quotientCost,quotientCost,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hr (sq_nonneg _)

theorem Angular.exact_suffices (h : Angular d b)
    (hw : Radial W) (hk : Below (power 2) (K (beta d b) γ))
    (hu : Below W (quotientCost (K (beta d b) γ))) (H₀ : ℝ) :
    Controls {f : Density d | Gas H₀ f} (product γ b) W := by
  obtain ⟨hA,hK⟩ := h.profiles γ
  exact h.family.ordinary_sufficient h.bounded (h.has_band γ) hA hK hw
    (hk.trans hK.shift_cmp.2) (hu.trans hK.shift_cmp.2.quotient) H₀

lemma quotient_gain (d : ℕ) (b : Kernel) (γ η : ℝ) {s : ℝ} (hs : 0 < s) :
    quotientCost (rawQ d b (momentCost η) γ) s = gain (beta d (b s)) γ η s := by
  rw [quotientCost,raw_gain _ _ _ _ hs,mul_div_cancel_left₀ _ (by positivity)]

theorem Angular.expo_suffices (h : Angular d b)
    (hw : Radial W) (ha : 0 < a) (hη : 0 < η) (he : η ≤ 2)
    (hu : Below W (gain (beta d b) γ η)) (H₀ M : ℝ) :
    Controls {f : Density d | expGas H₀ a η M f} (product γ b) W := by
  apply h.family.exponential_sufficient h.bounded (h.has_band γ)
    (h.profiles γ).1 (h.moment_profile γ hη he) hw ha hη he _ H₀ M
  obtain ⟨c,hc,hh⟩ := hu
  refine ⟨c,hc,?_⟩
  filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with s hs hx
  rw [quotient_gain _ _ _ _ hx]; exact hs

end P23081.V3

