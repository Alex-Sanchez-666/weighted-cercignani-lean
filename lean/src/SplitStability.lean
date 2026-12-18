import MomentPartition
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ} {X : Regime d}

lemma MomentSplit.estimate (h : MomentSplit X) (hf : ∀ {B f}, X B f → Measurable f)
    (hp : Profile P) (hb : WeightedBound X P) : ErrorBound X := by
  obtain ⟨k,C,hC,hc⟩ := hp.interpolate (d:=d)
  obtain ⟨A,hA,ha⟩ := hb
  obtain ⟨D,hD,hd⟩ := h k
  refine ⟨D+A+C*D,by finiteness,fun {B f} hx L hL => ?_⟩
  obtain ⟨S,hS,h₁,h₂⟩ := hd hx
  have hm := weighted_meas (hf hx) hp.wt_meas
  have hL' : 1 ≤ ENNReal.ofReal L := ENNReal.one_le_ofReal.mpr hL
  have hh : (∫⁻ x in Sᶜ, energyError f x) ≤ ENNReal.ofReal L * (A * scaleH B f) +
      ENNReal.ofReal ((L^2)⁻¹) * C * D := by
    refine (lintegral_mono (hc L hL f)).trans ?_
    rw [lintegral_add_left (measurable_const.mul hm),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ (by finiteness : ENNReal.ofReal ((L^2)⁻¹)*C ≠ ⊤)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((setLIntegral_le_lintegral _ _).trans (ha hx)) (zero_le _))
      (mul_le_mul_of_nonneg_left h₂ (zero_le _))
  change (∫⁻ x, energyError f x) ≤ _
  rw [← lintegral_add_compl _ hS]
  have hi := h₁.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (zero_le (scaleH B f)) hL') (zero_le D))
  refine (add_le_add hi hh).trans ?_
  rw [← add_assoc, mul_left_comm (ENNReal.ofReal L),← add_mul,
    show ENNReal.ofReal ((L^2)⁻¹)*C*D = C*D*ENNReal.ofReal ((L^2)⁻¹) by ring,
    mul_add (D+A+C*D)]
  exact add_le_add (mul_le_mul_of_nonneg_right le_self_add (zero_le _))
    (mul_le_mul_of_nonneg_right le_add_self (zero_le _))

theorem stability_from_split {H₀ γ : ℝ} (h : ∀ {B f}, X B f → Gas H₀ f)
    {C : ℝ≥0∞} (hc : C ≠ ⊤) (hr : ∀ {B f}, X B f → RotationBound d γ B C)
    (he : EnergyBound X) (hp : Profile P) (hb : WeightedBound X P)
    (hs : MomentSplit X) : StrongStable X P := by
  apply hb.stability
  exact (show StabilityData X H₀ γ from
    ⟨h,⟨C,hc,hr⟩,he,hp.core hb,hs.estimate (fun ht => (h ht).meas) hp hb⟩).stable

end P23081.V3

