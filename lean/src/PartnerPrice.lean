import ColdPacket
import PacketIntegral
import CappedSuffices
import LocalPowerLaw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ} {γ : ℝ}

def bathWeight (v : Vel d) := maxwell v * (1+‖v‖)^2

@[fun_prop] theorem bath_meas : Measurable (bathWeight (d:=d)) := by unfold bathWeight; fun_prop

lemma bath_pos (v : Vel d) : 0 < bathWeight v := by
  have := maxwell_pos v
  unfold bathWeight
  positivity

lemma Mild.bath (h : Mild γ P) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Vel d,
      P ‖x-y‖ * bathWeight y ≤ K * P (max 1 ‖x‖) *
        (algebraic (d+1) y * (1+spur γ ‖y-x‖)) := by
  obtain ⟨N,A,ha,hh⟩ := h.packet_growth d
  obtain ⟨T,ht,ht'⟩ := cold_packets d (N+2+(d+1))
  have hu : Decays (maxwell (d:=d)) 0 (N+2+(d+1)) T := by
    simpa [Decays,cool] using (ht' 1 le_rfl (by norm_num)).decay
  refine ⟨A*T,mul_pos ha (zero_lt_one.trans_le ht),?_⟩
  intro x y
  have hf := hh (x,y) (x,0)
  simp only [spread,radius,sub_self,norm_zero,add_zero,sub_zero] at hf
  have hv := hu.pay (n:=N+2) y
  rw [sub_zero,pow_add] at hv
  have hp := h.pos _ (le_max_left 1 ‖x‖)
  have hs := spur_nonneg γ (norm_nonneg (x-y))
  apply le_trans (mul_le_mul_of_nonneg_right hf (bath_pos _).le)
  rw [norm_sub_rev y x]
  unfold bathWeight
  linarith only [mul_le_mul_of_nonneg_left hv
    (show 0 ≤ A * P (max 1 ‖x‖) * (1+spur γ ‖x-y‖) by positivity)]

end P23081.V3

