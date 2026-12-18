import ThreeCosts
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {H₀ γ η a M : ℝ} {b : Kernel}

theorem AngularFamily.ordinary_charge (h : AngularFamily d b)
    (hA : Profile (rawA d b γ)) (hK : Profile (rawK d b γ))
    (hs : StrongStable (fixedClass (coupled γ b) {f : Density d | Gas H₀ f}) (rawA d b γ)) :
    TailCharge {f : Density d | Gas H₀ f} (coupled γ b) (rawK d b γ) id := by
  obtain ⟨C,hC,hc⟩ := hs
  obtain ⟨R,hR,K,hK',hk⟩ := h.log_absorb hA hK zero_lt_one
  refine ⟨R,hR,K+C,by finiteness,?_⟩
  intro f hf
  refine ⟨hotLog f,hotLog_meas hf.meas,fun _ => indicator_nonneg
    (fun _ _ => zero_le_one) _,fun _ h => ratio_free f h hR,?_⟩
  rw [← center_expr _ hf.meas,add_mul]
  have ht := hk R le_rfl hf
  rw [one_mul] at ht
  exact ht.trans (add_le_add le_rfl (hc ⟨rfl,hf⟩))

theorem AngularFamily.exponential_charge (h : AngularFamily d b)
    (hA : Profile (rawA d b γ)) (hQ : Profile (rawQ d b (momentCost η) γ))
    (ha : 0 < a) (hη : 0 < η) (hu : η ≤ 2)
    (hs : StrongStable (fixedClass (coupled γ b)
      {f : Density d | expGas H₀ a η M f}) (rawA d b γ)) :
    TailCharge {f : Density d | expGas H₀ a η M f} (coupled γ b)
      (rawQ d b (momentCost η) γ) (fun _ => 1) := by
  obtain ⟨C,hC,hc⟩ := hs
  obtain ⟨R,hR,K,hK,hk⟩ := h.moment_tail hA hQ ha hη hu M
  refine ⟨R,hR,K*(1+C),by finiteness,?_⟩
  intro f hf
  refine ⟨share f,share_meas hf.1.meas,fun v => (share_unit f v).1,fun _ h => ratio_exp f h hR,?_⟩
  rw [mul_assoc,add_mul,one_mul]
  exact (hk hf).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (hc ⟨rfl,hf⟩)) (zero_le _))


end P23081.V3

