import BeltData
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {H₀ Γ : ℝ} {g v t : ℕ → ℝ} {u : ℕ → Density d} {J : ℕ → ℝ≥0∞}

theorem belt_normal [NeZero d] (a : ∀ n, BeltData H₀ Γ (g n) (v n) (u n) (J n))
    (ht : ∀ n, 0 < t n) (he : ∀ n, baseH (u n) = ENNReal.ofReal (t n^2))
    (hb : Tendsto (fun n => baseH (u n)) atTop (𝓝 0))
    (hs : ∀ n, J n ≤ stepFee n * baseH (u n))
    (hk : Tight2 (fun n => normalized (u n) (t n))) :
    SpinClose (fun n => variation (normalized (u n) (t n)) anchorM) := by
  obtain ⟨C,hC,hc⟩ := belt_rotation (a 0).gas.dim
  have h (n) := (a n).gas
  have hf : VarySpin g (fun n => normalizedPair (u n) (t n)) := by
    intro ε hε
    have hh := ENNReal.Tendsto.mul_const stepFee_decay (Or.inr hC)
    rw [zero_mul] at hh
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hh _ hε] with n hn
    intro Q
    have hz := (hc (a n).angle.1 (fluctPair_meas (h n).meas) (a n).fluct Q).trans
      (mul_le_mul_of_nonneg_left (hs n) (zero_le _))
    refine (normalizedPair_spin (u n) (t n) (g n) Q).trans
      ((mul_le_mul_of_nonneg_left hz (zero_le _)).trans ?_)
    rw [he,show ENNReal.ofReal ((t n)⁻¹^2) * (C * (stepFee n * ENNReal.ofReal (t n^2))) =
      (ENNReal.ofReal ((t n)⁻¹^2) * ENNReal.ofReal (t n^2)) * (stepFee n*C) by ring,
      cancel_normal (ht n),one_mul]
    exact hn
  have hi (n) := (h n).normalized_sq (t n)
  have hj (n) := (h n).normalized_mass (ht n) (he n)
  refine hf.close (fun n => (a n).range) (fun n => normalizedPair_meas (h n).meas _)
    (fun n => (hi n).variation anchorM_sq)
    (variation_ends hi (fun n => (hj n).le) hk anchorM_sq
      (fixed_diffuse fun x => (anchorM_bound x).trans (maxwell_one x))) ?_
  unfold DifferenceSmall
  simp only [fun n => normalizedPair_cost (h n) (ht n) (he n)]
  exact hb

end P23081.V3

