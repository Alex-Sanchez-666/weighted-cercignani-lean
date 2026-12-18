import BeltRotation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {Γ : ℝ} {g : ℕ → ℝ} {U V : ℕ → Phase d → ℝ}

lemma uniform_kinetic {δ R : ℝ} (hδ : 0 < δ) (Γ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ γ ∈ Icc 0 Γ, ∀ r : ℝ, δ ≤ r → r ≤ R → 1 ≤ C * kinetic γ r := by
  let m := (min 1 δ)^Γ
  have ht : 0 < min 1 δ := by positivity
  have hm : 0 < m := Real.rpow_pos_of_pos ht Γ
  refine ⟨(ENNReal.ofReal m)⁻¹,ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne',?_⟩
  intro γ hg r hr hs
  rw [← ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    ((Real.rpow_le_rpow_of_exponent_ge ht (min_le_left _ _) hg.2).trans
      (Real.rpow_le_rpow ht.le ((min_le_right _ _).trans hr) hg.1))) (zero_le _)

def VarySpin (g : ℕ → ℝ) (U : ℕ → Phase d → ℝ) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ Q : Iso d, spinCost (kinetic (g n)) (U n) Q ≤ ε

theorem VarySpin.close (hg : ∀ n, g n ∈ Icc 0 Γ) (h : VarySpin g U) (hm : ∀ n, Measurable (U n))
    (hv : ∀ n, SqInt (V n)) (he : Ends V) (hw : DifferenceSmall U V) :
    SpinClose V := by
  intro ε hε
  obtain ⟨b,hb,hb'⟩ := small_coefficient (by finiteness : (4:ℝ≥0∞) ≠ ⊤)
    (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨t,ht,ht'⟩ := small_coefficient (by finiteness : (2:ℝ≥0∞) ≠ ⊤) hb
  obtain ⟨δ,R,hδ,hR,_,h₁⟩ := he t ht
  obtain ⟨C,hC,hk⟩ := uniform_kinetic (R:=R) hδ Γ
  obtain ⟨s,hs,hs'⟩ := small_coefficient hC hb
  filter_upwards [h s hs,h₁,ENNReal.tendsto_nhds_zero.mp hw t ht] with n hn hu ht
  intro Q
  have hi := spin_est (hk _ (hg n)) hC (hv n).meas (hm n) Q
  rw [(((hv n).pull (collide_preserves Q)).sub (hv n)).cost] at hi
  apply (ENNReal.ofReal_le_ofReal_iff hε.le).mp
  refine hi.trans ((mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (zero_le _)).trans hb')
  · exact (mul_le_mul_of_nonneg_left ((hn Q).trans le_self_add) (zero_le _)).trans hs'
  · rw [← two_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add hu ht) (zero_le _)).trans ht'


end P23081.V3

