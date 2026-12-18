import MassEnergyProfiles
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : ℝ → V} {p : R3 → ℝ} {m L q γ ν j : ℝ} {b : ℝ → ℝ}

/-- The actual extra moments are vector equalities. Mass and energy
    are already contained in Capped. -/
def SatisfiesMoments (F : ℝ → V) (p : R3 → ℝ) :=
  Integrable (changeField F p) ∧ (∫ x, changeField F p x) = 0

def momentRatios (m L : ℝ) (F : ℝ → V) : Set (Density 3) :=
  {f | ∃ p, f = tiltM p ∧ Capped L f ∧ (∀ᵐ x, m ≤ p x) ∧ SatisfiesMoments F p}

lemma exact_moments (ha : MomentProfiles F) :
    momentRatios m L F = boundedRatios m L (massEnergy F) := by
  ext f
  constructor
  · rintro ⟨p,rfl,hc,hb,hf⟩
    exact ⟨p,rfl,hc,hb,(physical_matches ha hc).mpr hf⟩
  rintro ⟨p,rfl,hc,hb,hf⟩
  exact ⟨p,rfl,hc,hb,(physical_matches ha hc).mp hf⟩

theorem SharpLaw.moment_threshold (h : SharpLaw 3 b ν j) (hg : -(3:ℝ) < γ)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (ha : MomentProfiles F) (q a : ℝ) :
    Controls (momentRatios m L F) (product γ b) (logWeight q a) ↔
      q < γ+ν ∨ q = γ+ν ∧ a ≤ j := by
  rw [exact_moments ha]
  exact h.bounded_threshold hg hm hm' hl (physical_profiles ha.1).1.continuousOn q a

theorem SharpLaw.moment_classification (h : SharpLaw 3 b ν j) (hg : -(3:ℝ) < γ)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (ha : MomentProfiles F) (q : ℝ) :
    (∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ p : R3 → ℝ, Capped L (tiltM p) →
      (∀ᵐ x, m ≤ p x) → SatisfiesMoments F p →
      c * ENNReal.ofReal (RawLog q p) ≤ diss (product γ b) (tiltM p)) ↔
      represented (massEnergy F) (powerW q) ∧ q ≤ γ+ν := by
  obtain ⟨hs,hu,hv⟩ := physical_profiles ha.1
  rw [← h.classification hg hm hm' hl hs hu hv]
  constructor
  · rintro ⟨c,hc,hf,he⟩
    exact ⟨c,hc,hf,fun p hp h₀ h₁ => he p hp h₀ ((physical_matches ha hp).mp h₁)⟩
  rintro ⟨c,hc,hf,he⟩
  exact ⟨c,hc,hf,fun p hp h₀ h₁ => he p hp h₀ ((physical_matches ha hp).mpr h₁)⟩

end P23081.V3

