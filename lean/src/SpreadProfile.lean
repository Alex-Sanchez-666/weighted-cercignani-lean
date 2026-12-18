import LocalPowerLaw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ} {γ : ℝ}

lemma spread_scale (p u : Phase d) :
    max ((max 1 (radius p)) / (max 1 (radius u))) ((max 1 (radius u)) / (max 1 (radius p))) ≤
      2 * spread u p := by
  have hs := spread_one u p
  have ht := radius_shift p u
  have hu := radius_back p u
  have hp := le_max_left (1:ℝ) (radius p)
  have hv := le_max_left (1:ℝ) (radius u)
  refine max_le ((div_le_iff₀ (zero_lt_one.trans_le hv)).mpr (max_le ?_ ?_))
    ((div_le_iff₀ (zero_lt_one.trans_le hp)).mpr (max_le ?_ ?_)) <;>
    nlinarith [le_max_right (1:ℝ) (radius p),le_max_right (1:ℝ) (radius u)]

lemma Mild.localize (h : Mild γ P) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r, 0 ≤ r →
      P r ≤ C * (1+spur γ r) * P (max 1 r) := by
  obtain ⟨T,ht,hu⟩ := h.small
  have hp := h.pos 1 le_rfl
  refine ⟨max 1 (T/P 1),le_max_left _ _,?_⟩
  intro r hr
  have hs := spur_nonneg γ hr
  rcases le_total 1 r with hx|hx
  · rw [max_eq_right hx]
    exact le_mul_of_one_le_left (h.pos _ hx).le
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by linarith))
  rw [max_eq_left hx,mul_right_comm]
  exact (hu r hr hx).trans (mul_le_mul ((div_le_iff₀ hp).mp (le_max_right _ _))
    ((spur_small γ hr hx).trans (le_add_of_nonneg_left zero_le_one))
    (Real.rpow_nonneg hr _) (by positivity))

lemma Mild.packet_growth (h : Mild γ P) (d : ℕ) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ p u : Phase d,
      P (radius p) ≤ C * P (max 1 (radius u)) * (spread u p)^N * (1+spur γ (radius p)) := by
  obtain ⟨N,hN⟩ := h.polynomial
  obtain ⟨c,hc,hh⟩ := h.localize
  have ht := zero_lt_one.trans_le hc
  refine ⟨N,c*4^N,by positivity,?_⟩
  intro p u
  have he := hN _ _ (le_max_left 1 (radius p)) (le_max_left 1 (radius u))
  have hu := h.pos _ (le_max_left 1 (radius u))
  have hb := spread_scale p u
  have hr : 0 ≤ radius p := norm_nonneg _
  have hs := spur_nonneg γ hr
  apply (hh _ hr).trans
  have ha := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) N)
    hu.le
  apply le_trans (mul_le_mul_of_nonneg_left (he.trans ha) (by positivity))
  rw [show (2:ℝ)*(2*spread u p) = 4*spread u p by ring,mul_pow]
  exact le_of_eq (by ring)

end P23081.V3

