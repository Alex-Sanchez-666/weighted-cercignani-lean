import BeltMoments
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {H₀ Γ : ℝ} {g v t : ℕ → ℝ} {u : ℕ → Density d} {J : ℕ → ℝ≥0∞}

lemma belt_decay (a : ∀ n, BeltData H₀ Γ (g n) (v n) (u n) (J n))
    (ht : ∀ n, 0 < t n) (he : ∀ n, baseH (u n) = ENNReal.ofReal (t n ^ 2))
    (hd : ∀ n, J n ≤ baseH (u n))
    (hz : Tendsto (fun n => baseH (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (t n)⁻¹ * errorMass (u n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := belt_quadratic (a 0).gas.dim
  have hu : Tendsto t atTop (𝓝 0) := by
    have hh := ((ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hz).sqrt
    simpa only [comp_apply,he,ENNReal.toReal_ofReal (sq_nonneg _),fun n => Real.sqrt_sq (ht n).le,
      ENNReal.toReal_zero,sqrt_zero] using hh
  have hh := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hu)
    (Or.inr (by finiteness : (2*C*2) ≠ ⊤))
  rw [ENNReal.ofReal_zero,mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le _)
  intro n
  have hx := (quadratic_error (u n)).trans (mul_le_mul_of_nonneg_left
    ((hc (a n)).trans (mul_le_mul_of_nonneg_left (add_le_add (hd n) le_rfl) (zero_le _)))
    (zero_le _))
  refine (mul_le_mul_of_nonneg_left hx (zero_le _)).trans ?_
  rw [he,← two_mul,show ENNReal.ofReal (t n)⁻¹ * (2 * (C * (2 * ENNReal.ofReal (t n ^ 2)))) =
    2*C*2*(ENNReal.ofReal (t n)⁻¹ * ENNReal.ofReal (t n ^ 2)) by ring,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (ht n).le),sq,inv_mul_cancel_left₀ (ht n).ne']

end P23081.V3

