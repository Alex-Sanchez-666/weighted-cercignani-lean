import CappedMoment
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {L γ : ℝ} {b W : ℝ → ℝ}

theorem Angular.capped (h : Angular d b) (hl : 1 < L) (hw : Radial W)
    (hb : Below W (A (beta d b) γ)) :
    Controls {f : Density d | Capped L f} (product γ b) W := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  obtain ⟨M,hm⟩ := capped_moment (d:=d) hl
  obtain ⟨K,hK,hr⟩ := h.rotation γ
  have ha := (h.profiles γ).1
  obtain ⟨k,hk,hu⟩ := hw.compare_all ha (hb.trans ha.shift_cmp.2)
  obtain ⟨C,hC,hs⟩ := h.family.exp_stable ha (by norm_num : (0:ℝ)<1/4)
    (by norm_num : (0:ℝ)<2) ((L+1)^2) M hK hr
  let F := 9+4*log L
  have hp : 0 < F := by unfold F; have := log_pos hl; positivity
  apply controls_of_upper (k:=ENNReal.ofReal (k*F) * C) (by finiteness)
  intro f hf
  change Capped L f at hf
  have he := hs (f:=f) (B:=product γ b) ⟨rfl,hf.gas h.dim hl,hm _ hf⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (zero_le _))
  rw [normCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hf.top] with v hv
  have ht := le_max_left (1:ℝ) ‖v‖
  rw [weighted,devSq,wt,← ENNReal.ofReal_mul (ha.pos _ ht).le,
    ← ENNReal.ofReal_mul (mul_pos hk hp).le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  have hz := bounded_ratio_phi hl (maxwell_pos v) (hf.pos _) hv
  exact (mul_le_mul_of_nonneg_left hz (hw.positive _ (norm_nonneg _)).le).trans
    ((mul_le_mul_of_nonneg_right (hu _ (norm_nonneg _)) (mul_nonneg hp.le (sq_nonneg _))).trans_eq
     (by unfold deviation F; ring))

end P23081.V3

