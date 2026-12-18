import NormalizePacket
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {m n : ℕ} {g : Vel d → ℝ} {a z : ℝ}

lemma algebraic_decay (d m : ℕ) : Decays (algebraic (d:=d) m) 0 m 1 := by
  intro x
  rw [sub_zero,algebraic,mul_inv_cancel₀ (by positivity)]

lemma power_log (m : ℕ) (v w : Vel d) (hz : ‖v-w‖ ≤ z) :
    log (algebraic m v / algebraic m w) ≤ m * log (1+z) := by
  have hp := (norm_nonneg _).trans hz
  rw [algebraic,algebraic,inv_div_inv,← div_pow,log_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have h := norm_le_norm_sub_add w v
  rw [norm_sub_rev] at h
  nlinarith [norm_nonneg v]

lemma flat_power (d m : ℕ) : FlatLoss (algebraic (d:=d) m) m := by
  intro v w z hz ht
  refine (power_log m v w hz).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Real.log_le_log (by linarith)
  nlinarith

lemma power_packet (hn : n ≤ m) (d : ℕ) :
    PacketData (algebraic (d:=d) m) 0 n (1+m) := by
  refine ⟨⟨(algebraic_cont _).measurable,algebraic_pos _,by simp,?_⟩,
    (algebraic_decay d m).weaken (fun x => (algebraic_pos _ x).le) hn (by simp)⟩
  intro v w z hz
  have h := (norm_nonneg _).trans hz
  apply (power_log m v w hz).trans
  have hi : log (1+z) ≤ z+z^2 := by linarith [log_le_sub_one_of_pos (show 0 < 1+z by positivity),sq_nonneg z]
  apply le_trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg m))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _)))

lemma PacketData.enlarge {K : ℝ} (hp : PacketData g 0 n K) (ha : 0 < a) :
    PacketData (a • g) 0 n (max K (a*K)) := by
  have he := hp.weaken (le_max_left K (a*K))
  refine ⟨⟨measurable_const.mul hp.meas,fun x => mul_pos ha (hp.pos _),he.scale,?_⟩,?_⟩
  · intro v w z hz
    simp only [Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ha.ne']
    exact he.shift _ _ _ hz
  intro v
  rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hp.decay _) ha.le).trans (le_max_right _ _)

lemma FlatLoss.scaled {J : ℝ} (h : FlatLoss g J) (ha : 0 < a) : FlatLoss (a • g) J := by
  intro v w z hz ht
  simp only [Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ha.ne']
  exact h v w z hz ht
end P23081.V3

