import PartnerPrice
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ} {γ : ℝ}

lemma bath_int (γ : ℝ) (x : Vel d) :
    (∫⁻ y : Vel d, pillow y * (1+ENNReal.ofReal (spur γ ‖y-x‖))) ≤
      pillowMass d + spurMass d γ := by
  have hs : Measurable (fun y : Vel d => ENNReal.ofReal (spur γ ‖y‖)) := by
    unfold spur; fun_prop
  calc
    _ ≤ ∫⁻ y, pillow y + ENNReal.ofReal (spur γ ‖y-x‖) := by
      apply lintegral_mono; intro y; dsimp only
      rw [mul_add,mul_one]
      exact add_le_add le_rfl (mul_le_of_le_one_left' (pillow_one _))
    _ = _ := by rw [lintegral_add_left pillow_meas,shifted_lint hs]; rfl

theorem Mild.partner [NeZero d] (h : Mild γ P) (hg : -(d:ℝ) < γ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ x : Vel d,
      (∫⁻ y : Vel d, ENNReal.ofReal (P ‖x-y‖) * ENNReal.ofReal (bathWeight y))
        ≤ K * wt P ‖x‖ := by
  obtain ⟨C,hc,hh⟩ := h.bath d
  have hm := pillowMass_fin d
  have hs := spurMass_fin hg
  refine ⟨ENNReal.ofReal C * (pillowMass d + spurMass d γ),by finiteness,?_⟩
  intro x
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bath_int γ x) (zero_le _))
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wt_fin _ _))]
  apply lintegral_mono; intro y; dsimp only
  rw [← ENNReal.ofReal_mul' (bath_pos _).le]
  have hp := h.pos _ (le_max_left 1 ‖x‖)
  apply (ENNReal.ofReal_le_ofReal (hh x y)).trans_eq
  rw [ENNReal.ofReal_mul (mul_pos hc hp).le, ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_mul (algebraic_pos _ _).le,
    ENNReal.ofReal_add zero_le_one (spur_nonneg γ (norm_nonneg _)), ENNReal.ofReal_one]; rfl

end P23081.V3

