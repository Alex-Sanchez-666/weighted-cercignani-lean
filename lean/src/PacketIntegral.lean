import PacketPayment
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def PriceBound (d : ℕ) (B : Kernel) (q : Kernel) (P : ℝ → ℝ) (n : ℕ) :=
  ∀ (k T : ℝ), 0 ≤ k → 0 < T → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (f g h : Vel d → ℝ) (u v : Vel d),
      Measurable f → Measurable g → Measurable h → (∀ x, 0 < g x) → (∀ x, 0 < h x) →
      Decays g u n T → Decays h v n T →
      CoversLoss f (tensor2 g h) (packetPay (u,v) k (tensor2 g h)) q →
      debit B f (tensor2 g h) ≤ C * wt P ‖u-v‖

variable {b q : Kernel} {γ : ℝ}

theorem Charge.price_bound (h : Charge d b q) (ha : AngularFamily d b)
    (hg : -(d:ℝ) < γ) (hp : Mild γ (rawQ d b q γ)) :
    ∃ n, PriceBound d (coupled γ b) q (rawQ d b q γ) n := by
  haveI : NeZero d := ⟨by have := ha.dim; omega⟩
  obtain ⟨N,J,hJ,hj⟩ := hp.packet_growth d
  have hm := pillowMass_fin d
  have hs := spurMass_fin hg
  have hu := area_fin d
  refine ⟨orderNeeded d N,?_⟩
  intro k T hk ht
  let A := ENNReal.ofReal (J*k*(T*T))
  have hA : A ≠ ⊤ := ENNReal.ofReal_ne_top
  let M := pillowMass d * (pillowMass d + spurMass d γ)
  have hM : M ≠ ⊤ := by unfold M; finiteness
  refine ⟨area d * (A*M),by finiteness,?_⟩
  intro f g j u v hf h₁ h₂ hg hj' hd he hq
  apply le_trans (hq.bound ha h γ hf (tensor_meas h₁ h₂)
    (packetPay_meas _ _ (tensor_meas h₁ h₂)))
  rw [mul_assoc (area d),mul_right_comm A]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (cushion_int γ (u,v)) (zero_le _))
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hA (wt_fin _ _))]
  apply lintegral_mono; intro p
  exact inflated_pay hp.toProfile hJ hk ht ht hd he hg hj' p (hj p (u,v))

end P23081.V3

