import LandauCriterion
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
theorem uniform_lower (hd : 2 ≤ d) (H₀ Γ : ℝ) {ν₀ : ℝ} (hp : 0 < ν₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ {γ ν δ : ℝ} {f : Density d}, Gas H₀ f →
      γ ∈ Icc 0 Γ → ν ∈ Icc ν₀ 2 → 2 ≤ γ+ν → δ ∈ Ioc 0 1 →
      ENNReal.ofReal c * entropy (bracket (γ+ν-2)) f ≤ grazingD γ ν δ f := by
  obtain ⟨C,hC,hc⟩ := uniform hd H₀ Γ hp
  have hi : 0 < C+1 := by positivity
  have hh : C+1 ≠ ⊤ := by finiteness
  have ht := ENNReal.inv_ne_top.mpr hi.ne'
  refine ⟨((C+1)⁻¹).toReal,ENNReal.toReal_pos (ENNReal.inv_pos.mpr hh).ne' ht,?_⟩
  intro γ ν δ f hf hg hn hγ hδ
  rw [ENNReal.ofReal_toReal ht,ENNReal.inv_mul_le_iff hi.ne' hh]
  exact (hc hf hg hn hγ hδ).trans (mul_le_mul_of_nonneg_right le_self_add (zero_le _))

end P23081.V3

