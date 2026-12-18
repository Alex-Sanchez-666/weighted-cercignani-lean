import PacketField
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g h f : Vel d → ℝ} {K L : ℝ} {u v : Vel d}
    {p p' : Phase d} {r θ : ℝ}

def packetPay (u : Phase d) (k : ℝ) (F : Phase d → ℝ) (p : Phase d) :=
  k * spread u p ^ 4 * F p

@[fun_prop] lemma packetPay_meas (u : Phase d) (k : ℝ) {F : Phase d → ℝ} (hm : Measurable F) :
    Measurable (packetPay u k F) := by
  unfold packetPay spread; fun_prop

lemma Packet.local_cost (hg : Packet g u K) (hh : Packet h v L)
    (hp : ∀ x, 0 < f x) (hf : Flight p p' r θ) (hx : tensor2 f f p' ≤ tensor2 f f p) :
    supporting (tensor2 f f p) (tensor2 f f p') (tensor2 g h p) (tensor2 g h p') ≤
      (4*(K+L)^2) * spread (u,v) p^2 * (r*θ)^2 * tensor2 g h p := by
  have ht : 1 ≤ (K+L)*spread (u,v) p :=
    one_le_mul_of_one_le_of_one_le (by linarith [hg.scale,hh.scale]) (spread_one _ _)
  refine (supporting_small (mul_pos (hp _) (hp _)) hx
    (mul_pos (hg.pos _) (hh.pos _)) (mul_pos (hg.pos _) (hh.pos _))
    (mul_pos hf.pos hf.ang.1).le ht (hg.pair hh hf)).trans ?_
  exact le_of_eq (by unfold tensor2; ring)

lemma Packet.squared (hg : Packet g u K) (hh : Packet h v L)
    (hp : ∀ x, 0 < f x) (hf : Flight p p' r θ) (hx : tensor2 f f p' ≤ tensor2 f f p)
    {q k : ℝ} (hq : (r*θ)^2 ≤ 6 * spread (u,v) p^2 * q) (ht : 0 ≤ q)
    (hk : 24*(K+L)^2 ≤ k) :
    supporting (tensor2 f f p) (tensor2 f f p') (tensor2 g h p) (tensor2 g h p') ≤
      q * packetPay (u,v) k (tensor2 g h) p := by
  have ht' : 0 < tensor2 g h p := mul_pos (hg.pos _) (hh.pos _)
  refine (hg.local_cost hh hp hf hx).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 4*(K+L)^2 * spread (u,v) p^2)) ht'.le)
  unfold packetPay
  linarith only [mul_le_mul_of_nonneg_right hk
    (show 0 ≤ q * spread (u,v) p^4 * tensor2 g h p by positivity)]

lemma logCost_lower {x : ℝ} (hh : 0 ≤ x) : x ≤ (1+x)*log (1+x) := by
  have hp : 0 < 1+x := by positivity
  have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) hp.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ hp.ne',add_sub_cancel_left] at h
  exact h

end P23081.V3

