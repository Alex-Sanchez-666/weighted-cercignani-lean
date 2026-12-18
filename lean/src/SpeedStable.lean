import SpeedNormalize
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
namespace Speed

variable {g : ℝ → ℝ≥0∞} {X : Regime d} {H₀ : ℝ}

structure StabilityData (X : Regime d) (H₀ : ℝ) (g : ℝ → ℝ≥0∞) : Prop where
  gas : ∀ {B f}, X B f → Gas H₀ f
  rotate : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {B f}, X B f → RotationBound d g B C
  energy : EnergyBound X
  core : CoreBound X
  error : ErrorBound X

theorem StabilityData.stable (ha : AwayPositive g) (h : StabilityData X H₀ g) : BaseStable X := by
  by_contra hx
  choose B f hf hp hd using base_counter hx
  have hg (n) := h.gas (hf n)
  haveI : NeZero d := ⟨by have := (hg 0).dim; omega⟩
  choose t ht he using fun n => normalize_exists (hg n) (hp n)
  have hl (n) : diss (B n) (f n) ≤ baseH (f n) :=
    (hd n).trans (mul_le_of_le_one_left (zero_le _) (stepFee_one n))
  have hd' : Tendsto (fun n => diss (B n) (f n)) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.mul_const stepFee_decay (Or.inr (by finiteness : (2:ℝ≥0∞) ≠ ⊤))
    rw [zero_mul] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le _)
      (fun n => (hd n).trans (mul_le_mul_of_nonneg_left
        ((baseH_le _).trans (hg n).deviation_bound) (zero_le _)))
  obtain ⟨C,hC,hc⟩ := h.rotate
  have hr (n) := hc (hf n)
  have hz := base_tendsto hg (gas_converges hg (h.energy B f hf hd') (gas_close ha hg hC hr hd'))
  have hk := h.core.tight hf ht he hl
  exact perturb_contradiction hg ht he
    (normalize_spin ha hg ht he hz hC hr hd stepFee_decay hk) hk (h.error.decay hf ht he hl hz)

theorem free_stable {γ : ℝ} {b : Kernel} (h : AngularFamily d b) (hA : Profile (rawA d b γ))
    (hK : Profile (rawK d b γ)) (hk : Below (power 2) (rawK d b γ))
    (H₀ : ℝ) {C : ℝ≥0∞} (ha : AwayPositive g) (hc : C ≠ ⊤) (hr : RotationBound d g (coupled γ b) C) :
    StrongStable (fixedClass (coupled γ b) {f : Density d | Gas H₀ f}) (rawA d b γ) := by
  have hw := h.weighted_bound (Y:={f : Density d | Gas H₀ f}) (H₀:=H₀) hA (fun _ hf => hf)
  apply hw.stability
  apply StabilityData.stable (X:=fixedClass (coupled γ b) {f : Density d | Gas H₀ f}) (H₀:=H₀) ha
  have hs := h.free_partition hA hK hk hw
  refine ⟨fun hx => hx.2,⟨C,hc,?_⟩,?_,hA.core hw,hs.estimate (fun ht => ht.2.meas) hA hw⟩
  · intro B f hx
    rw [hx.1]
    exact hr
  · intro B f hx hd
    apply (h.energy_tight hA hK hk).lift (H₀:=H₀) (fun n => (hx n).2)
    simpa only [fun n => (hx n).1] using hd

end Speed
end P23081.V3

