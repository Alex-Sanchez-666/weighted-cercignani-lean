import SignedScale
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b W : ℝ → ℝ} {γ : ℝ}

theorem Angular.transverse (h : Angular d b) (γ : ℝ) : TransverseBound d (product γ b) := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  by_contra hn
  choose u hu hh hm hd using transverse_counter (product_meas h.meas γ) hn
  exact h.signed_contradiction hu hh hm hd

theorem Angular.signed_spectral (h : Angular d b) (hw : Radial W)
    (hb : Below W (A (beta d b) γ)) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, SqInt g → Transverse g →
      fullCost g (fun x => ENNReal.ofReal (W x)) ≤ K * dirForm (product γ b) (changePair g) := by
  obtain ⟨C,hC,hc⟩ := h.linear_bound γ
  obtain ⟨T,hT,ht⟩ := h.transverse γ
  have hp := (h.profiles γ).1
  obtain ⟨D,hd,hu⟩ := hw.compare_all hp (hb.trans hp.shift_cmp.2)
  refine ⟨ENNReal.ofReal D*(C*(1+T)),by finiteness,?_⟩
  intro g hg hq
  rw [mul_assoc,mul_assoc C,add_mul,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((hc hg).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (ht hg hq)) (zero_le _))) (zero_le _))
  rw [fullCost,fullCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro x; dsimp only [sqWeighted,wt]
  rw [← mul_assoc,← ENNReal.ofReal_mul hd.le]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hu _ (norm_nonneg x))) (zero_le _)

end P23081.V3

