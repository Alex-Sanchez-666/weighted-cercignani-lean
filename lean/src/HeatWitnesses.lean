import HeatFailures
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {γ ν H₀ q : ℝ} {b : ℝ → ℝ}

lemma PolarClass.heat_index (h : PolarClass d b ν) {x : ℝ} (hx : ν < x) :
    ∃ ρ : ℝ, ρ < x ∧ HeatAngular d b ρ := by
  rcases h with ⟨rfl,ha,hm⟩|ha
  · exact ⟨_,hx,ha.heat⟩
  rcases ha.range.1.eq_or_lt with e|e
  · subst ν
    obtain ⟨ρ,hp,hu⟩ := exists_between (lt_min hx (by norm_num : (0:ℝ)<2))
    exact ⟨ρ,hu.trans_le (min_le_left _ _),ha.heat_log hp (hu.trans_le (min_le_right _ _))⟩
  exact ⟨_,hx,ha.heat e⟩

theorem PolarClass.heat_witnesses (h : PolarClass d b ν) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) :
    (γ+ν < 2 → ∃ ε ∈ Ioo (0:ℝ) (1/2), ∀ q, HeatFailure d (product γ b) H₀ q (bulkShare ε)) ∧
    (∀ q, γ+ν-2 < q → HeatFailure d (product γ b) H₀ q rareShare) := by
  constructor
  · intro hk
    obtain ⟨ρ,hp,hh⟩ := h.heat_index (show ν < 2-γ by linarith)
    exact hh.bulk_failure hg h₀ (by linarith)
  intro q hk
  obtain ⟨ρ,hp,hh⟩ := h.heat_index (show ν < 2+q-γ by linarith)
  exact hh.rare_failure hg h₀ (by linarith)

theorem HeatFailure.uncontrolled {B : Kernel} {α : ℝ → ℝ}
    (h : HeatFailure d B H₀ q α) :
    ¬ Controls {f : Density d | SmoothGas H₀ f} B (bracket q) := by
  rintro ⟨c,hc,hc',hh⟩
  obtain ⟨R,hR,hr⟩ := (h.1.and (h.2 c.toReal (ENNReal.toReal_pos hc.ne' hc'))).exists
  rw [ENNReal.ofReal_toReal hc'] at hr
  exact hr.not_ge (hh _ hR)
end P23081.V3

