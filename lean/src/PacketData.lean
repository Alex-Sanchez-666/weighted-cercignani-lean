import TrioCost
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure PacketData (g : Vel d → ℝ) (u : Vel d) (n : ℕ) (K : ℝ) : Prop extends Packet g u K where
  decay : Decays g u n K

variable {B q : Kernel} {P : ℝ → ℝ} {n : ℕ} {k K : ℝ}

lemma PriceBound.real (h : PriceBound d B q P n) (hp : Profile P)
    (hk : 0 ≤ k) (hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f g j : Vel d → ℝ} {u v : Vel d},
      Measurable f → PacketData g u n K → PacketData j v n K →
      CoversLoss f (tensor2 g j) (packetPay (u,v) k (tensor2 g j)) q →
      PairBudget B f g j (C * P (max 1 ‖u-v‖)) := by
  obtain ⟨C,hC,hc⟩ := h k K hk hK
  refine ⟨max 1 C.toReal,le_max_left _ _,?_⟩
  intro f g j u v hf hg hj hr
  have hh := hp.pos _ (le_max_left 1 ‖u-v‖)
  refine ⟨by positivity,?_⟩
  rw [ENNReal.ofReal_mul (by positivity)]
  refine (hc f g j u v hf hg.meas hj.meas hg.pos hj.pos hg.decay hj.decay hr).trans
    (mul_le_mul_of_nonneg_right ?_ (zero_le _))
  exact (ENNReal.ofReal_toReal hC).ge.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end P23081.V3

