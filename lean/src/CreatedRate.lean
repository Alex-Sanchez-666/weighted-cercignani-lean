import EnergyUnits
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {t₀ γ ν H₀ a M : ℝ} {b : ℝ → ℝ}

/-- The creation theorem is an input on the unit-energy laws. This implication
uses the same rate on all finite intervals with left endpoint t₀. -/
theorem PolarClass.rate_of_creation (hp : PolarClass d b ν)
    (hg : 0 < γ) (h₀ : 0 < H₀) (ha : 0 < a) (ht : 2 ≤ 2*γ+ν)
    (f : ℝ → Density d) (H : ℝ → ℝ) (μ : ℝ → Measure (Vel d))
    (hf : ∀ t, t₀ ≤ t → EntropyTrajectory (product γ b) f H t₀ t)
    (hi : H t₀ ≤ H₀)
    (hm : ∀ t, (d:ℝ)^(γ/2)*t₀ ≤ t → lawWeight (μ t) a (createdOrder γ ν) ≤ ENNReal.ofReal M)
    (he : ∀ t, t₀ ≤ t → stateLaw (f t) = (μ ((d:ℝ)^(γ/2)*t)).map (dilate d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, t₀ ≤ t → H t ≤ exp (-c*(t-t₀))*H t₀ := by
  have hd := hp.indices.dim
  haveI : NeZero d := ⟨by omega⟩
  have hu : 0 < (d:ℝ) := by exact_mod_cast (NeZero.pos d)
  have hv : 0 < a / (√(d:ℝ))^(createdOrder γ ν) :=
    div_pos ha (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hu) _)
  obtain ⟨c,hc,hh⟩ := hp.positive_time hg h₀ hv M ht
  refine ⟨c,hc,fun t hh' => hh (hf t hh') hi ?_⟩
  intro x hx
  have hs := ((hf t hh').level h₀ hi hx).meas
  rw [dilate_moment hs (he x hx.1)]
  exact hm _ (mul_le_mul_of_nonneg_left hx.1 (Real.rpow_nonneg hu.le _))

end P23081.V3

