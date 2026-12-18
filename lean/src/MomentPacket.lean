import EnvelopeFlight
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g h f : Vel d → ℝ} {K L J R η : ℝ} {u v : Vel d}
    {p p' : Phase d} {r θ : ℝ}

lemma moment_quadratic {S : ℝ} (hs : 1 ≤ S) (hr : 0 < r)
    (hθ : θ ∈ front) (he : 0 < η) (hu : η ≤ 2)
    (hc : r ≤ S ∨ r^2*θ^2 ≤ r^η) :
    (r*θ)^2 ≤ 6 * S^2 * momentCost η r θ := by
  have h₁ : 0 ≤ θ := hθ.1.le
  have h₂ : θ ≤ 2 := by linarith [hθ.2,pi_le_four]
  have ht : 1 ≤ 6*S^2 := by nlinarith
  have hp : (r*θ)^2 ≤ 6*S^2 * (r^2*θ^2) := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (by positivity) ht
  rw [momentCost,mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ hp
  rcases hc with h|h
  swap
  · exact hp.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hb : r^2 ≤ S^2*r^η := by
    rcases le_total 1 r with hx|hx
    · exact (pow_le_pow_left₀ hr.le h 2).trans
        (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hx he.le))
    have hi := Real.rpow_le_rpow_of_exponent_ge hr hx hu
    rw [Real.rpow_two] at hi
    exact hi.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hs))
  rw [mul_pow,mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 2) (sq_nonneg r)]

set_option maxHeartbeats 700000 in
theorem Packet.moment_pay (hg : Packet g u K) (hh : Packet h v L)
    (hp : LogEnvelope f R η J) (he : 0 < η) (hu : η ≤ 2)
    (h₁ : ‖u‖ ≤ R) (h₂ : ‖v‖ ≤ R) (hw : u = v ∨ R ≤ ‖u-v‖) :
    CoversLoss f (tensor2 g h)
      (packetPay (u,v) (24*(K+L)^2 + 260*J) (tensor2 g h)) (momentCost η) := by
  intro p p' r θ hf hx
  have ht : 0 < tensor2 g h p := mul_pos (hg.pos _) (hh.pos _)
  have hy : 0 < tensor2 f f p' := mul_pos (hp.pos _) (hp.pos _)
  have hs := spread_one (u,v) p
  have hj := hp.coef
  by_cases hc : r ≤ spread (u,v) p ∨ r^2*θ^2 ≤ r^η
  · exact hg.squared hh hp.pos hf hx (moment_quadratic hs hf.pos hf.ang he hu hc)
      (by unfold momentCost; have := hf.pos; positivity) (by linarith)
  push Not at hc
  have hr := hs.trans hc.1.le
  have hb : R ≤ radius (u,v) := by
    rcases hw with h|h
    · have ht' := radius_shift p (u,v)
      rw [hf.rad,show radius (u,v) = 0 by simp [radius,h]] at ht'
      linarith only [ht',hc.1]
    exact h
  have hm := hp.pair_bound (u:=(u,v)) he hu hf hr h₁ h₂ hb
  apply (supporting_cap hy hx ht.le (mul_pos (hg.pos _) (hh.pos _)).le).trans
  rw [momentCost,min_eq_left hc.2.le,packetPay]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)) ht.le)
  have hk := mul_le_mul (show 260*J ≤ 24*(K+L)^2+260*J from le_add_of_nonneg_left (by positivity))
    (pow_le_pow_right₀ hs (by norm_num : 2 ≤ 4)) (sq_nonneg _) (by positivity)
  have hv := mul_le_mul_of_nonneg_right hk (mul_nonneg ht.le (Real.rpow_nonneg hf.pos.le η))
  linarith only [hv]

end P23081.V3

