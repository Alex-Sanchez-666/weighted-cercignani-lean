import SharpLogLaw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : ℝ → V} {m L γ ν j : ℝ} {b : ℝ → ℝ}

theorem SharpLaw.threshold (h : SharpLaw 3 b ν j) (hg : -(3:ℝ) < γ)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (ha : ContinuousOn F (Ioi 0))
    {S : Set (Density 3)} (h₀ : radialTests m L F ⊆ S) (h₁ : ∀ f ∈ S, Capped L f)
    (q a : ℝ) :
    Controls S (product γ b) (logWeight q a) ↔
      q < γ+ν ∨ q = γ+ν ∧ a ≤ j := by
  rw [h.angular_tail hg (logWeight_radial q a) hm hm' hl ha h₀ h₁,
    (powLog_compare q a).back,(h.value γ).test, powLog_order]

theorem SharpLaw.bounded_threshold (h : SharpLaw 3 b ν j) (hg : -(3:ℝ) < γ)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (ha : ContinuousOn F (Ioi 0)) (q a : ℝ) :
    Controls (boundedRatios m L F) (product γ b) (logWeight q a) ↔
      q < γ+ν ∨ q = γ+ν ∧ a ≤ j :=
  h.threshold hg hm hm' hl ha tests_in_ratios (by rintro _ ⟨_,_,hc,_⟩; exact hc) q a

theorem SharpLaw.sharp_radial (h : SharpLaw 3 b ν j) (hg : -(3:ℝ) < γ)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (ha : ContinuousOn F (Ioi 0)) (q a : ℝ) :
    Controls (radialTests m L F) (product γ b) (logWeight q a) ↔
      q < γ+ν ∨ q = γ+ν ∧ a ≤ j :=
  h.threshold hg hm hm' hl ha (Subset.refl _) (by
    intro f hf; obtain ⟨_,_,hc,_⟩ := tests_in_ratios hf; exact hc) q a

end P23081.V3

