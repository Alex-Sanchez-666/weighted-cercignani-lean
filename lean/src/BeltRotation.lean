import BeltTail
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν δ t γ Γ L r H₀ : ℝ} {S : ℝ → ℝ} {f : Density d} {F : Phase d → ℝ}

variable {N : ℕ} {q : ℝ} {D : ℝ≥0∞}


lemma belt_mono (d : ℕ) (hv : 0 ≤ ν) (ht : SmallAngle t) (x : ℝ) :
    foldB (belt d 0 t) x ≤ foldB (belt d ν t) x := by
  by_cases hx : x ∈ front
  · simp only [foldB,indicator_of_mem hx,belt,strip]
    apply ENNReal.ofReal_le_ofReal
    by_cases hy : x ∈ Ioo t (2*t)
    · simp only [indicator_of_mem hy]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge ht.1 (by linarith [ht.2]) (by linarith))
        (pow_nonneg (Real.sin_pos_of_mem_Ioo (front_sub hx)).le _)
    simp [hy]
  simp [foldB,hx]

lemma belt_dominates (d : ℕ) (hv : 0 ≤ ν) (ht : SmallAngle t) (γ : ℝ) :
    Dominates (product γ (belt d ν t)) (kinetic γ) (foldB (belt d 0 t)) := by
  intro r hr x
  exact (mul_le_mul_of_nonneg_left (belt_mono d hv ht x) (zero_le _)).trans
    (product_dominates γ _ r hr x)

theorem belt_rotation (hd : 2 ≤ d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {γ ν : ℝ} {F : Phase d → ℝ} {D}, 0 ≤ ν →
      Measurable F → BeltBound γ ν F D →
      ∀ Q : Iso d, spinCost (kinetic γ) F Q ≤ C * D := by
  haveI : NeZero d := ⟨by omega⟩
  have ht : SmallAngle (1/4) := by norm_num [SmallAngle]
  have h0 := belt_angular hd 0 ht
  obtain ⟨C,hC,hc⟩ := h0.uniform_gap
  refine ⟨C,hC,?_⟩
  intro γ ν F D hv hF hf Q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf _ (constant_scale ht)) (zero_le _))
  change _ ≤ C * dirForm (product γ (belt d ν (1/4))) F
  have hB := product_meas (belt_angular hd ν ht).meas γ
  have hg : Measurable (kinetic γ) := by unfold kinetic; fun_prop
  rw [spin_polar hg hF,dirForm_polar hB hF,← lintegral_const_mul' _ _ hC]
  apply lintegral_mono; intro v
  dsimp only
  rw [← lintegral_const_mul' _ _ hC]
  apply lintegral_mono; intro r
  have hm := hF.comp (state_cont_right v r.val).measurable
  apply le_trans (mul_le_mul_of_nonneg_left
    (hc _ hm _ (turn_preserves Q)) (zero_le _))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((belt_dominates d hv ht γ).form (foldB_meas h0.meas) r hm) (zero_le _)

end P23081.V3

