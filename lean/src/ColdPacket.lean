import StretchPower
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {x y : Vel d} {K J t a z : ℝ} {n : ℕ} {g h : Vel d → ℝ}

lemma jump_square (hx : ‖x-y‖ ≤ z) :
    ‖y‖^2-‖x‖^2 ≤ 2 * (1+‖x‖) * (z+z^2) := by
  have hz := (norm_nonneg _).trans hx
  have hh : ‖y‖ ≤ z + ‖x‖ := by
    have he := norm_le_norm_sub_add y x
    rw [norm_sub_rev] at he
    linarith
  nlinarith [pow_le_pow_left₀ (norm_nonneg y) hh 2,mul_nonneg (norm_nonneg x) (sq_nonneg z)]

lemma cool_shift (ht : 1 ≤ t) (hu : t ≤ 2) (hx : ‖x-y‖ ≤ z) :
    log (cool t x / cool t y) ≤ 4 * (1+‖x‖) * (z+z^2) := by
  have hp := zero_lt_one.trans_le ht
  have hz := (norm_nonneg _).trans hx
  rw [log_div (cool_pos hp _).ne' (cool_pos hp _).ne',cool_log hp,cool_log hp]
  have hi := mul_le_mul (jump_square hx) (pow_le_pow_left₀ hp.le hu 2)
    (sq_nonneg t) (by positivity)
  linarith only [hi]

lemma Packet.weaken (hg : Packet g x K) (hk : K ≤ J) : Packet g x J := by
  refine ⟨hg.meas,hg.pos,hg.scale.trans hk,?_⟩
  intro v w z hz
  have := (norm_nonneg _).trans hz
  exact (hg.shift _ _ _ hz).trans (by gcongr)

lemma PacketData.weaken (hg : PacketData g x n K) (hk : K ≤ J) : PacketData g x n J :=
  ⟨hg.toPacket.weaken hk,hg.decay.weaken (fun _ => (hg.pos _).le) le_rfl hk⟩

lemma PacketData.scaled (hg : PacketData g x n K) (ha : 0 < a) (hu : a ≤ 1) :
    PacketData (a • g) x n K := by
  refine ⟨⟨measurable_const.mul hg.meas,fun _ => mul_pos ha (hg.pos _),hg.scale,?_⟩,?_⟩
  · intro v w z hz
    simp only [Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ha.ne']
    exact hg.shift _ _ _ hz
  · intro v
    rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
    exact (mul_le_of_le_one_left (mul_nonneg (by positivity) (hg.pos v).le) hu).trans (hg.decay v)

lemma cold_packets (d n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 ≤ t → t ≤ 2 → PacketData (d:=d) (cool t) 0 n K := by
  obtain ⟨C,hc,h⟩ := cold_decay d n
  refine ⟨max 4 C,le_max_of_le_left (by norm_num),?_⟩
  intro t ht hu
  have hp := cool_pos (d:=d) (zero_lt_one.trans_le ht)
  have hg : Packet (d:=d) (cool t) 0 4 := by
    refine ⟨(cool_cont t).measurable,hp,by norm_num,?_⟩
    intro v w z hz
    rw [sub_zero]; exact cool_shift ht hu hz
  exact ⟨hg.weaken (le_max_left _ _),(h t ht hu).weaken (fun _ => (hp _).le)
    le_rfl (le_max_right _ _)⟩

end P23081.V3

