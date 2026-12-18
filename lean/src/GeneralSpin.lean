import WpCriteria
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def AwayPositive (g : ℝ → ℝ≥0∞) :=
  ∀ {δ R : ℝ}, 0 < δ → 1 ≤ R →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : ℝ, δ ≤ r → r ≤ R → 1 ≤ C * g r

namespace Speed

variable {δ R : ℝ} {g : ℝ → ℝ≥0∞} {C : ℝ≥0∞} {F G : Phase d → ℝ}

theorem spin_region (hk : ∀ r : ℝ, δ ≤ r → r ≤ R → 1 ≤ C * g r)
    (F G : Phase d → ℝ) (Q : Iso d) (p : Phase d) :
    field2 (F ∘ collide Q - F) p ≤
    4 * (C * (g (radius p) * deltaSq G (p,collide Q p)) +
      (border δ R F G (collide Q p) + border δ R F G p)) := by
  change deltaSq F (p,collide Q p) ≤ _
  by_cases he : p ∈ discarded δ R
  · have he' : collide Q p ∈ discarded δ R := by
      change radius (collide Q p) < δ ∨ R < radius (collide Q p)
      rw [radius_collide]
      exact he
    simp only [border,indicator_of_mem he,indicator_of_mem he']
    exact (edge_bound _ _ _).trans (mul_le_mul_of_nonneg_left
      (le_add_left (add_le_add le_self_add le_self_add)) (zero_le _))
  · have ht : δ ≤ radius p ∧ radius p ≤ R :=
      ⟨le_of_not_gt (fun h => he (Or.inl h)),le_of_not_gt (fun h => he (Or.inr h))⟩
    rw [← mul_assoc C]
    exact (delta_bound _ G _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_left' (hk _ ht.1 ht.2))
        (add_le_add le_add_self le_add_self)) (zero_le _))

theorem spin_est (hk : ∀ r : ℝ, δ ≤ r → r ≤ R → 1 ≤ C * g r) (hc : C ≠ ⊤)
    (hf : Measurable F) (hg : Measurable G) (Q : Iso d) :
    sqCost (F ∘ collide Q - F) ≤ 4 * (C * spinCost g G Q +
      ((edge2 δ R F + sqCost (G-F)) + (edge2 δ R F + sqCost (G-F)))) := by
  have hi := border_meas hf hg δ R
  have ht := hi.comp (collide_preserves Q).measurable
  have he := lintegral_mono (μ:=volume) (spin_region hk F G Q)
  rw [lintegral_const_mul' _ _ (by finiteness : (4:ℝ≥0∞) ≠ ⊤),
    lintegral_add_right _ (show Measurable
      (fun p => border δ R F G (collide Q p) + border δ R F G p) from ht.add hi),
    lintegral_const_mul' _ _ hc,lintegral_add_left (show Measurable
      (fun p => border δ R F G (collide Q p)) from ht),
    (collide_preserves Q).lintegral_comp hi,border_int hf] at he
  exact he

def SpinFading (g : ℝ → ℝ≥0∞) (U : ℕ → Phase d → ℝ) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ Q : Iso d, spinCost g (U n) Q ≤ ε

variable {g : ℝ → ℝ≥0∞} {U V : ℕ → Phase d → ℝ}
theorem SpinFading.close (ha : AwayPositive g) (h : SpinFading g U) (hm : ∀ n, Measurable (U n))
    (hv : ∀ n, SqInt (V n)) (he : Ends V) (hw : DifferenceSmall U V) :
    SpinClose V := by
  intro ε hε
  obtain ⟨b,hb,hb'⟩ := small_coefficient (by finiteness : (4:ℝ≥0∞) ≠ ⊤)
    (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨t,ht,ht'⟩ := small_coefficient (by finiteness : (2:ℝ≥0∞) ≠ ⊤) hb
  obtain ⟨δ,R,hδ,hR,_,h₁⟩ := he t ht
  obtain ⟨C,hC,hk⟩ := ha hδ hR
  obtain ⟨s,hs,hs'⟩ := small_coefficient hC hb
  filter_upwards [h s hs,h₁,ENNReal.tendsto_nhds_zero.mp hw t ht] with n hn hu ht
  intro Q
  have hi := spin_est hk hC (hv n).meas (hm n) Q
  rw [(((hv n).pull (collide_preserves Q)).sub (hv n)).cost] at hi
  apply (ENNReal.ofReal_le_ofReal_iff hε.le).mp
  refine hi.trans ((mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (zero_le _)).trans hb')
  · exact (mul_le_mul_of_nonneg_left ((hn Q).trans le_self_add) (zero_le _)).trans hs'
  · rw [← two_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add hu ht) (zero_le _)).trans ht'

def RotationBound (d : ℕ) (g : ℝ → ℝ≥0∞) (B : Kernel) (C : ℝ≥0∞) :=
  ∀ F : Phase d → ℝ, Measurable F → ∀ Q : Iso d,
    spinCost g F Q ≤ C * dirForm B F

end Speed
end P23081.V3

