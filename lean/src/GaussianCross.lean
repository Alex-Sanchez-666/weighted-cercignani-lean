import FisherPayment
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ t : ℝ} {u v : Vel d} {p : Phase d}

lemma mild_power (q : ℝ) : Mild q (power q) := by
  refine ⟨power_profile _,1,le_rfl,?_⟩
  intro r _ _
  rw [one_mul]; exact le_rfl

lemma gaussian_cross [NeZero d] (hg : -(d:ℝ) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {t : ℝ}, 1 ≤ t → t ≤ 2 → ∀ u v : Vel d,
    FisherBound γ (translated t u) (translated t v) (C * wt (power (γ+2)) ‖u-v‖) := by
  have hp := mild_power (γ+2)
  obtain ⟨N,J,hJ,hj⟩ := hp.packet_growth d
  obtain ⟨K,hK,hk⟩ := cold_packets d (orderNeeded d N)
  have ht' := zero_lt_one.trans_le hK
  have hm := pillowMass_fin d
  have hs := spurMass_fin (by linarith : -(d:ℝ) < γ+2)
  let A := ENNReal.ofReal (J*64*(K*K))
  have hA : A ≠ ⊤ := ENNReal.ofReal_ne_top
  let M := pillowMass d * (pillowMass d + spurMass d (γ+2))
  have hM : M ≠ ⊤ := by unfold M; finiteness
  refine ⟨A*M,by finiteness,?_⟩
  intro t ht hu u v i j
  have h₁ := (hk t ht hu).displace u
  have h₂ := (hk t ht hu).displace v
  rw [mul_right_comm A]
  apply le_trans _ (mul_le_mul_of_nonneg_left (cushion_int (γ+2) (u,v)) (zero_le _))
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hA (wt_fin _ _))]
  apply lintegral_mono; intro p
  exact (fisher_pay ht hu u v p i j γ).trans
    (inflated_pay hp.toProfile hJ (by norm_num) ht' ht' h₁.decay h₂.decay
      h₁.pos h₂.pos p (hj p (u,v)))

end P23081.V3

