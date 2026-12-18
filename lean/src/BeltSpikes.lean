import BeltCount
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem belt_spikes (hd : 2 ≤ d) (H₀ Γ : ℝ) {ν₀ : ℝ} (hp : 0 < ν₀) :
    ∃ A : ℝ, 2 ≤ A ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {γ ν : ℝ} {f : Density d} {D},
      BeltData H₀ Γ γ ν f D → ν₀ ≤ ν → spikeCost γ f A ≤ C * D := by
  obtain ⟨K,hK,C,hC,hc⟩ := belt_levels hd H₀ Γ
  let N := 2 * densityDim d
  have hN : N ≠ 0 := by unfold N densityDim beltDim; omega
  let A := K * 4^N
  let B := (2:ℝ)^N
  have ha : 2 ≤ A := hK.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))
  have hb : 1 < B := one_lt_pow₀ (by norm_num) hN
  let q := ENNReal.ofReal ((1/2:ℝ)^ν₀)
  have hq : q < 1 :=
    ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hp)
  have hf : (1-q)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne'
  refine ⟨A*B,ha.trans (le_mul_of_one_le_right (by linarith) hb.le),
    ENNReal.ofReal (log (A*B^2)) * (C * (1-q)⁻¹),by finiteness,?_⟩
  intro γ ν f D a hn
  have hu (j : ℕ) : levelCost γ f (A * B^j) ≤ C * (q^j * D) := by
    change levelCost γ f (K * 4^N * ((2:ℝ)^N)^j) ≤ _
    rw [← dyadic_level K N]
    exact (hc a _ (dyadic_small j)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (dyadic_rate hp hn _) (zero_le _)) (zero_le _))
  refine (spike_cost_count (by linarith : 1 < A) hb a.gas.pos a.gas.meas γ).trans
    ((mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum hu) (zero_le _)).trans ?_)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,ENNReal.tsum_geometric,mul_assoc,mul_assoc,mul_assoc C]

end P23081.V3

