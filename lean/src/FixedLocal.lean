import FixedComparison
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open scoped NNReal
variable {K : Kernel} {S : Set (R3 × R3)}

theorem fixedLower (γ : ℝ) (hs : IsCompact S) (hd : ∀ p ∈ S, p.1 ≠ p.2) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ S, c ≤ fixedWeight γ p := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  have hc : ContinuousOn (fixedWeight γ) S := by
    intro p hp
    have he := norm_pos_iff.mpr (sub_ne_zero.mpr (hd p hp))
    have hr : ContinuousAt (fun z : R3 × R3 => ‖z.1-z.2‖^γ) p :=
      (continuousAt_fst.sub continuousAt_snd).norm.rpow_const (Or.inl he.ne')
    unfold fixedWeight M gaussian
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.div_const (ContinuousAt.mul (by fun_prop) hr) _
  obtain ⟨p,hp,hm⟩ := hs.exists_isMinOn h hc
  have h1 := Mpos p.1
  have h2 := Mpos p.2
  have h3 := norm_pos_iff.mpr (sub_ne_zero.mpr (hd p hp))
  exact ⟨fixedWeight γ p,by unfold fixedWeight; positivity,fun _ hy => hm hy⟩

theorem fixedLocal (hk : CutoffRegime K ∨ ∃ ν, GrazingRegime K ν)
    (hs : IsCompact S) (hd : ∀ p ∈ S, p.1 ≠ p.2) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : R3 ≃ₗᵢ[ℝ] R3, ∀ g : R3 → ℝ, ∀ {C : ℝ≥0},
      LipschitzWith C g →
      ENNReal.ofReal c * (∫⁻ p in S, ENNReal.ofReal (fixedJump L g p ^ 2)
        ∂(volume : Measure R3).prod volume) ≤ 4*ENNReal.ofReal (quadraticForm K g) := by
  obtain ⟨a,ha,hm⟩ := fixedLower K.γ hs hd
  obtain ⟨b,hb,hf⟩ := fixedComparison hk
  refine ⟨b*a,by positivity,?_⟩
  intro L g C hl
  rw [ENNReal.ofReal_mul hb.le,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le _)) (hf L g hl)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact le_trans (lintegral_mono_ae ((ae_restrict_mem hs.measurableSet).mono fun p hp =>
    mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hm p hp)) (zero_le _)))
    (lintegral_mono' Measure.restrict_le_self (le_refl (fixedCost K.γ g L)))
end P23081
