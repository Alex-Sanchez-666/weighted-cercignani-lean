import ScaleControl
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {X : Regime d} {B : ℕ → Kernel} {f : ℕ → Vel d → ℝ} {t : ℕ → ℝ}

lemma ErrorBound.decay (h : ErrorBound X) (hx : ∀ n, X (B n) (f n))
    (ht : ∀ n, 0 < t n) (he : ∀ n, baseH (f n) = ENNReal.ofReal (t n ^ 2))
    (hd : ∀ n, diss (B n) (f n) ≤ baseH (f n))
    (hz : Tendsto (fun n => baseH (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (t n)⁻¹ * errorMass (f n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := h
  have hu : Tendsto t atTop (𝓝 0) := by
    have hh := ((ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hz).sqrt
    simpa only [comp_apply,he,ENNReal.toReal_ofReal (sq_nonneg _),fun n => Real.sqrt_sq (ht n).le,
      ENNReal.toReal_zero,sqrt_zero] using hh
  have hs : Tendsto (fun n => cubert (t n)) atTop (𝓝 0) := by
    simpa only [cubert,Real.zero_rpow (by norm_num : (3:ℝ)⁻¹ ≠ 0)] using
      hu.rpow_const (p:=(3:ℝ)⁻¹) (Or.inr (by norm_num))
  have hs' := ENNReal.tendsto_ofReal (hs.const_mul 3)
  rw [mul_zero,ENNReal.ofReal_zero] at hs'
  have hh := ENNReal.Tendsto.const_mul hs' (Or.inr hC)
  rw [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun n => zero_le _)
  filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one)] with n hn
  let s := cubert (t n)
  have hp : 0 < s := Real.rpow_pos_of_pos (ht n) _
  have hk : 1 ≤ (s^2)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ hp.le hn.le)
  refine (mul_le_mul_of_nonneg_left (hc (hx n) _ hk) (zero_le _)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (hd n) le_rfl) (zero_le _)) le_rfl) (zero_le _)).trans ?_
  rw [he]
  have hb := balance_power hp
  rw [show s^3 = t n from cubert_cube (ht n).le] at hb
  exact hb.le

end P23081.V3

