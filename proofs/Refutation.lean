import Production
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081

theorem refutation (k : ℝ) (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ 2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ (liftG g) ∧
      Function.support (liftG g) ⊆ {x | 1 < ‖x‖ ∧ ‖x‖ < 2} ∧
      ∀ (K : Kernel) (c₁ c₂ η : ℝ), 0 < c₁ → 0 < c₂ → 0 < η →
        ∃ ε ∈ Ioo 0 η, (∀ u, M u/2 ≤ density g ε u ∧ density g ε u ≤ 3*M u/2) ∧
        (∫ u : R3, (density g ε u - M u) • v k (speed u)) = ε • vec 0 0 1 0 (c₄ k) 0 ∧
        (∫ u : R3, (density g ε u - M u) • u) = 0 ∧
        ε ≤ entropy3 g (k-2) ε ∧ ε ≤ entropy3 g k ε ∧
        D K (density g ε) < c₁ * entropy3 g (k-2) ε ∧
        D K (density g ε) < c₂ * entropy3 g k ε := by
  obtain ⟨g,ht,hu,hm,hw,hl⟩ := simultaneousFailure k h0 h1 h2
  refine ⟨g,ht,hu,?_⟩
  intro K c d η hc hd hη
  have h₃ := (hl K (k-2) (by simp)).eventually (gt_mem_nhds hc)
  have h₄ := (hl K k (by simp)).eventually (gt_mem_nhds hd)
  have hi : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 η :=
    by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)] with x hx hy using ⟨hx,hy⟩
  obtain ⟨ε,he,⟨hb,ha,hf⟩,h₁,h₂⟩ := (hi.and (hw.and (h₃.and h₄))).exists
  exact ⟨ε,he,hb,(hm ε).1,(hm ε).2,ha,hf,(div_lt_iff₀ (he.1.trans_le ha)).mp h₁,
    (div_lt_iff₀ (he.1.trans_le hf)).mp h₂⟩
end P23081
