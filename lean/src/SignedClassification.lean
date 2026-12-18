import RepresentationNeed
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : ℝ → V} {q m L γ ν j : ℝ} {b : ℝ → ℝ}

theorem SharpLaw.classification (h : SharpLaw 3 b ν j) (hg : -(3:ℝ) < γ)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (ha : AnalyticOnNhd ℝ F (Ioi 0))
    (mass : represented F (fun _ => 1)) (kin : represented F (fun r => r^2)) :
    RawClass m L q F (product γ b) ↔ represented F (powerW q) ∧ q ≤ γ+ν := by
  have he := h.bounded_threshold hg hm hm' hl ha.continuousOn q 0
  rw [and_iff_left h.log_nonneg,← le_iff_lt_or_eq] at he
  constructor
  · intro hu
    have hr := hu.representation h.toAngular hg hm hm' hl ha mass kin
    exact ⟨hr,he.mp ((RawClass.compensated hr).mp hu)⟩
  rintro ⟨hr,hq⟩
  exact (RawClass.compensated hr).mpr (he.mpr hq)

end P23081.V3

