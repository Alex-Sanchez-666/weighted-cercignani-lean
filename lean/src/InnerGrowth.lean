import InnerPayment
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
namespace Speed

variable {Λ P : ℝ → ℝ} {γ : ℝ}

structure LocalPrice (Λ P : ℝ → ℝ) : Prop extends Profile P where
  bound : ∃ T : ℝ, 1 ≤ T ∧ ∀ r, 0 ≤ r → r < 1 → P r ≤ T * innerRate Λ r

lemma LocalPrice.localize (h : LocalPrice Λ P) (hΛ : RadialFactor d γ Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r, 0 ≤ r →
      P r ≤ C * (1+innerRate Λ r) * P (max 1 r) := by
  obtain ⟨T,ht,hu⟩ := h.bound
  have hp := h.pos 1 le_rfl
  refine ⟨max 1 (T/P 1),le_max_left _ _,?_⟩
  intro r hr
  have hs := hΛ.inner_nn r
  rcases le_or_gt 1 r with hx|hx
  · rw [max_eq_right hx]
    exact le_mul_of_one_le_left (h.pos _ hx).le
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by linarith))
  rw [max_eq_left hx.le,mul_right_comm]
  exact (hu r hr hx).trans (mul_le_mul ((div_le_iff₀ hp).mp (le_max_right _ _))
    (le_add_of_nonneg_left zero_le_one) hs (by positivity))

lemma LocalPrice.packet_growth (h : LocalPrice Λ P) (hΛ : RadialFactor d γ Λ) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ p u : Phase d,
      P (radius p) ≤ C * P (max 1 (radius u)) * (spread u p)^N * (1+innerRate Λ (radius p)) := by
  obtain ⟨N,hN⟩ := h.polynomial
  obtain ⟨c,hc,hh⟩ := h.localize hΛ
  have ht := zero_lt_one.trans_le hc
  refine ⟨N,c*4^N,by positivity,?_⟩
  intro p u
  have he := hN _ _ (le_max_left 1 (radius p)) (le_max_left 1 (radius u))
  have hu := h.pos _ (le_max_left 1 (radius u))
  have hb := spread_scale p u
  have hr : 0 ≤ radius p := norm_nonneg _
  have hs := hΛ.inner_nn (radius p)
  apply (hh _ hr).trans
  have ha := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) N)
    hu.le
  apply le_trans (mul_le_mul_of_nonneg_left (he.trans ha) (by positivity))
  rw [show (2:ℝ)*(2*spread u p) = 4*spread u p by ring,mul_pow]
  exact le_of_eq (by ring)

variable {b q : Kernel}

theorem price_bound (h : Charge d b q) (ha : AngularFamily d b)
    (hΛ : RadialFactor d γ Λ) (hp : LocalPrice Λ (rawQ d b q γ)) :
    ∃ n, PriceBound d (coupled γ b) q (rawQ d b q γ) n := by
  haveI : NeZero d := ⟨by have := ha.dim; omega⟩
  obtain ⟨N,J,hJ,hj⟩ := hp.packet_growth hΛ
  have hm := pillowMass_fin d
  have hs := hΛ.inner_fin
  have hu := area_fin d
  refine ⟨orderNeeded d N,?_⟩
  intro k T hk ht
  let A := ENNReal.ofReal (J*k*(T*T))
  have hA : A ≠ ⊤ := ENNReal.ofReal_ne_top
  let M := pillowMass d * (pillowMass d + innerMass d Λ)
  have hM : M ≠ ⊤ := by unfold M; finiteness
  refine ⟨area d * (A*M),by finiteness,?_⟩
  intro f g j u v hf h₁ h₂ hg hj' hd he hq
  apply le_trans (hq.bound ha h γ hf (tensor_meas h₁ h₂)
    (packetPay_meas _ _ (tensor_meas h₁ h₂)))
  rw [mul_assoc (area d),mul_right_comm A]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (cushion_int hΛ (u,v)) (zero_le _))
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hA (wt_fin _ _))]
  apply lintegral_mono; intro p
  exact inflated_pay hΛ hp.toProfile hJ hk ht ht hd he hg hj' p (hj p (u,v))

end Speed
end P23081.V3

