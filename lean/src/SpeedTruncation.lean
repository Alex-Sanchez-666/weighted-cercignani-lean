import ScaleAngles
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
structure MinorFactor (m : ℝ → ℝ) : Prop where
  meas : Measurable m
  pos : ∀ r, 0 < r → 0 < m r ∧ m r ≤ 1
  floor : ∀ δ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ s, δ ≤ s → c ≤ m s
  large : ∀ r, 1 ≤ r → m r = 1

variable {m Λ b : ℝ → ℝ} {γ : ℝ}

theorem RadialFactor.minor (h : RadialFactor d γ Λ) (hb : Angular d b) :
    ∃ (m : ℝ → ℝ) (c : ℝ), MinorFactor m ∧ 0 < c ∧
      lowerKernel (coupled γ (scaleAngles b m)) (factored Λ b) c := by
  obtain ⟨C,hC,hc⟩ := h.large.2
  refine ⟨lowerRatio Λ γ C,C⁻¹,⟨measurable_const.min (measurable_const.mul h.ratio_meas),
    fun r hr => ⟨lt_min zero_lt_one (mul_pos hC (h.ratio_pos hr)),min_le_left _ _⟩,?_,?_⟩,
    inv_pos.mpr hC,?_⟩
  · intro δ hδ
    obtain ⟨k,hk,hh⟩ := h.ratio_floor hδ
    exact ⟨min 1 (C*k),by positivity,fun s hs =>
      min_le_min le_rfl (mul_le_mul_of_nonneg_left (hh _ hs) hC.le)⟩
  · intro r hr
    have hp := zero_lt_one.trans_le hr
    apply min_eq_left
    rw [factorRatio,← mul_div_assoc,one_le_div (by positivity)]
    exact hc r hr
  intro r hr θ ht _
  rw [coupled,product,scaleAngles,factored]
  split
  · rename_i ht'
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hb.nonneg _ ⟨ht,ht'⟩)
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (C*factorRatio Λ γ r))
      (by positivity : 0 ≤ C⁻¹*r^γ))
    rw [factorRatio]; exact le_of_eq (by field_simp)
  rw [mul_zero]

def speedWeight (m : ℝ → ℝ) (γ r : ℝ) := ENNReal.ofReal (r^γ) * ENNReal.ofReal (m r)

lemma MinorFactor.away (h : MinorFactor m) (γ : ℝ) : AwayPositive (speedWeight m γ) := by
  intro δ R hδ hR
  obtain ⟨C,hC,hc⟩ := kinetic_lower γ hδ hR
  obtain ⟨k,hk,hh⟩ := h.floor _ hδ
  have hv := ENNReal.ofReal_pos.mpr hk
  refine ⟨C*(ENNReal.ofReal k)⁻¹,ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr hv.ne'),?_⟩
  intro r hr hs
  rw [speedWeight,mul_mul_mul_comm]
  apply one_le_mul_of_one_le_of_one_le (hc _ hr hs)
  rw [← ENNReal.inv_mul_cancel hv.ne' ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hh _ hr)) (zero_le _)
end P23081.V3

