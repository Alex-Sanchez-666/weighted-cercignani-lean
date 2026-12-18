import FixedBandBridge
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {γ H₀ η a M : ℝ} {W : ℝ → ℝ}

theorem AngularFamily.ordinary_sufficient (h : AngularFamily d b)
    (hb : SecondBound d b) (hi : HasBand d γ (coupled γ b))
    (hA : Profile (rawA d b γ)) (hK : Profile (rawK d b γ))
    (hw : Radial W) (hk : Below (power 2) (rawK d b γ))
    (hu : Below W (quotientCost (rawK d b γ))) (H₀ : ℝ) :
    Controls {f : Density d | Gas H₀ f} (coupled γ b) W := by
  obtain ⟨C,hC,hr⟩ := hi.rotation h.dim (h.coupled_meas γ)
  have hs := h.free_stable hA hK hk H₀ hC hr
  exact three_costs (fun _ hf => hf) hw hA hK (h.log_bounds hb γ) hu hs
    (h.ordinary_charge hA hK hs) (hi.spikes h.dim H₀)

theorem AngularFamily.exponential_sufficient (h : AngularFamily d b)
    (hb : SecondBound d b) (hi : HasBand d γ (coupled γ b))
    (hA : Profile (rawA d b γ)) (hQ : Profile (rawQ d b (momentCost η) γ))
    (hw : Radial W) (ha : 0 < a) (hη : 0 < η) (he : η ≤ 2)
    (hu : Below W (quotientCost (rawQ d b (momentCost η) γ))) (H₀ M : ℝ) :
    Controls {f : Density d | expGas H₀ a η M f} (coupled γ b) W := by
  obtain ⟨C,hC,hr⟩ := hi.rotation h.dim (h.coupled_meas γ)
  have hs := h.exp_stable hA ha hη H₀ M hC hr
  exact three_costs (fun _ hf => hf.1) hw hA hQ (h.exp_bounds hb γ he) hu hs
    (h.exponential_charge hA hQ ha hη he hs) (hi.spikes h.dim H₀)

end P23081.V3

