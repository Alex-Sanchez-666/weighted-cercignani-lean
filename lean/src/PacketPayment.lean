import PacketDecay
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g h : Vel d → ℝ} {u v : Vel d} {C D k J γ : ℝ} {N : ℕ}
    {P : ℝ → ℝ}

def orderNeeded (d N : ℕ) := N+4+(d+1)
def sep (u : Phase d) := max 1 (radius u)

lemma real_pay (hP : Profile P)
    (hJ : 0 < J) (hk : 0 ≤ k)
    (hh : Decays g u (orderNeeded d N) C) (hj : Decays h v (orderNeeded d N) D)
    (hg : ∀ x, 0 < g x) (hp : ∀ x, 0 < h x)
    (p : Phase d)
    (he : P (radius p) ≤ J * P (sep (u,v)) * spread (u,v) p^N * (1+spur γ (radius p))) :
    P (radius p) * packetPay (u,v) k (tensor2 g h) p ≤
      (J*k*(C*D) * P (sep (u,v))) *
        (algebraic (d+1) (p.1-u) * (algebraic (d+1) (p.2-v)*(1+spur γ (radius p)))) := by
  have hx : 0 < tensor2 g h p := mul_pos (hg _) (hp _)
  have hu := hP.pos _ (le_max_left 1 (radius (u,v)))
  have hs := spur_nonneg γ (show 0 ≤ radius p from norm_nonneg _)
  have hs' : 0 < P (sep (u,v)) := hu
  have ht := hh.pair (n:=N+4) hj hg hp p
  rw [pow_add] at ht
  unfold packetPay
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
  have hy := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ J * k * P (sep (u,v)) * (1+spur γ (radius p)) by positivity)
  linarith only [hy]

lemma inflated_pay (hP : Profile P) (hJ : 0 < J) (hk : 0 ≤ k) (hc : 0 < C) (hd : 0 < D)
    (hh : Decays g u (orderNeeded d N) C) (hj : Decays h v (orderNeeded d N) D)
    (hg : ∀ x, 0 < g x) (hp : ∀ x, 0 < h x)
    (p : Phase d)
    (he : P (radius p) ≤ J * P (sep (u,v)) * spread (u,v) p^N * (1+spur γ (radius p))) :
    ENNReal.ofReal (P (radius p)) * ENNReal.ofReal (packetPay (u,v) k (tensor2 g h) p) ≤
      (ENNReal.ofReal (J*k*(C*D)) * wt P (radius (u,v))) * cushion γ (u,v) p := by
  have hx : 0 < tensor2 g h p := mul_pos (hg _) (hp _)
  have ht : 0 ≤ packetPay (u,v) k (tensor2 g h) p := by unfold packetPay; positivity
  have hs := spur_nonneg γ (show 0 ≤ radius p from norm_nonneg _)
  have hs' : 0 < P (sep (u,v)) := hP.pos _ (le_max_left _ _)
  rw [mul_comm,← ENNReal.ofReal_mul ht,mul_comm (packetPay _ _ _ _)]
  apply le_trans (ENNReal.ofReal_le_ofReal (real_pay hP hJ hk hh hj hg hp p he))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity : 0 ≤ J*k*(C*D)),
    ENNReal.ofReal_mul (algebraic_pos _ _).le,ENNReal.ofReal_mul (algebraic_pos _ _).le,
    ENNReal.ofReal_add zero_le_one hs,ENNReal.ofReal_one]
  exact le_rfl

end P23081.V3

