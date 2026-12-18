import PacketLoss
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g h f : Vel d → ℝ} {K L J : ℝ} {u v : Vel d}
    {p p' : Phase d} {r θ : ℝ}

lemma log_quadratic {S : ℝ} (hs : 1 ≤ S) (hz : r*θ ≤ 2*S) (hr : 0 ≤ r*θ) :
    (r*θ)^2 ≤ 6 * S^2 * logCost r θ := by
  rw [logCost,← mul_pow]
  apply (logCost_lower (sq_nonneg _)).trans
  exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ hr hz 2])
    (log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))

lemma log_nonneg_cost (r θ : ℝ) : 0 ≤ logCost r θ :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

theorem Packet.cold_log (hg : Packet g u K) (hh : Packet h u L) (hp : ∀ x, 0 < f x) :
    CoversLoss f (tensor2 g h) (packetPay (u,u) (24*(K+L)^2) (tensor2 g h)) logCost := by
  intro p p' r θ hf hx
  apply hg.squared hh hp hf hx _ (log_nonneg_cost _ _) le_rfl
  apply log_quadratic (spread_one _ _) _ (mul_pos hf.pos hf.ang.1).le
  have he := radius_shift p (u,u)
  rw [hf.rad,show radius (u,u) = 0 by simp [radius]] at he
  nlinarith [hf.ang.2,pi_le_four,hf.pos]

lemma ratio_flat (hg : Packet g u K) (hh : Packet h v L)
    (h₁ : FlatLoss g J) (h₂ : FlatLoss h J) (hf : Flight p p' r θ) (hz : 1 ≤ r*θ) :
    log (tensor2 g h p / tensor2 g h p') ≤ (2*J)*logCost r θ := by
  rw [pair_log hg.pos hh.pos,logCost,← mul_pow,two_mul,add_mul]
  exact add_le_add (h₁ _ _ _ hf.left hz) (h₂ _ _ _ hf.right hz)

theorem Packet.hot_log (hg : Packet g u K) (hh : Packet h v L)
    (hp : ∀ x, 0 < f x) (hj : 0 < J) (h₁ : FlatLoss g J) (h₂ : FlatLoss h J) :
    CoversLoss f (tensor2 g h)
      (packetPay (u,v) (24*(K+L)^2 + 2*J) (tensor2 g h)) logCost := by
  intro p p' r θ hf hx
  have ht : 0 < tensor2 g h p := mul_pos (hg.pos _) (hh.pos _)
  have ht' : 0 < tensor2 g h p' := mul_pos (hg.pos _) (hh.pos _)
  have hy : 0 < tensor2 f f p' := mul_pos (hp _) (hp _)
  have hl := log_nonneg_cost r θ
  have hs := spread_one (u,v) p
  rcases le_total (r*θ) 1 with hz|hz
  · exact hg.squared hh hp hf hx (log_quadratic hs (by linarith)
      (mul_pos hf.pos hf.ang.1).le) hl (by linarith)
  rcases le_total (tensor2 g h p) (tensor2 g h p') with hu|hu
  · exact (supporting_falling hy hx ht.le hu).trans (by unfold packetPay; positivity)
  apply (supporting_local (hy.trans_le hx) hy ht ht' hu).2.trans
  apply le_trans (mul_le_mul_of_nonneg_left (ratio_flat hg hh h₁ h₂ hf hz) ht.le)
  have hq : 2*J ≤ (24*(K+L)^2 + 2*J) * spread (u,v) p^4 :=
    (le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs))
  unfold packetPay
  linarith only [mul_le_mul_of_nonneg_right hq
    (mul_nonneg ht.le hl)]

end P23081.V3

