import SignedCancel
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ} {k : ℝ}

theorem Profile.const_toll (h : Profile P) (d : ℕ) (hk : 0 ≤ k) :
    totalToll (d:=d) P (fun _ => k) ≠ ⊤ := by
  obtain ⟨N,hN⟩ := h.polynomial
  obtain ⟨T,ht,ht'⟩ := cold_packets d (N+(d+1))
  have hu : Decays (maxwell (d:=d)) 0 (N+(d+1)) T := by
    simpa [Decays,cool] using (ht' 1 le_rfl (by norm_num)).decay
  have hc := zero_lt_one.trans_le ht
  have hm := h.pos 1 le_rfl
  let C := 2^N * P 1 * k * T
  have hh : 0 ≤ C := by unfold C; positivity
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (a:=ENNReal.ofReal C)
    ENNReal.ofReal_ne_top (pillowMass_fin d))
  rw [pillowMass,← lintegral_const_mul _ pillow_meas]
  apply lintegral_mono; intro x; dsimp only [wt,pillow,dens]
  have hp := h.pos _ (le_max_left 1 ‖x‖)
  rw [← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_mul hh]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := hN _ 1 (le_max_left 1 ‖x‖) le_rfl
  have h₂ : max (max 1 ‖x‖/1) (1/max 1 ‖x‖) ≤ 1+‖x‖ := by
    rw [div_one]
    exact max_le (max_le (by simp) (by simp)) ((div_le_self zero_le_one
      (le_max_left _ _)).trans (by simp))
  have hs := hu.pay (n:=N) x
  rw [sub_zero] at hs
  have he := maxwell_pos x
  apply (mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)) _)
    hm.le)) (mul_nonneg he.le hk)).trans
  rw [mul_pow]
  unfold C
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2^N*P 1*k by positivity)]

end P23081.V3

