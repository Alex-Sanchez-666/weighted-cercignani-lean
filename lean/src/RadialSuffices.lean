import SpeedRotation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {m b Λ W : ℝ → ℝ} {γ : ℝ}

theorem MinorFactor.sufficient (h : MinorFactor m) (hb : Angular d b)
    (hw : Radial W) (hk : Below (power 2) (K (beta d b) γ))
    (hu : Below W (quotientCost (K (beta d b) γ))) (H₀ : ℝ) :
    Controls {f : Density d | Gas H₀ f} (coupled γ (scaleAngles b m)) W := by
  obtain ⟨ha,hk'⟩ := hb.profiles γ
  have hi := h.scaled hb
  have h₁ : RayCmp (rawA d (scaleAngles b m) γ) (rawA d (fun _ => b) γ) :=
    RayCmp.same fun x hx => by rw [rawA,rawA,h.preserve b hx]
  have h₂ : RayCmp (rawK d (scaleAngles b m) γ) (rawK d (fun _ => b) γ) :=
    RayCmp.same fun x hx => by rw [rawK,rawK,h.preserve b hx]
  have hA := h₁.profile ha (hi.rawA_meas γ)
  have hK := h₂.profile hk' (hi.rawK_meas γ)
  have h₃ := hk'.shift_cmp.2.trans h₂.cmp.2
  obtain ⟨C,hC,hr⟩ := h.rotation hb γ
  have hs := Speed.free_stable hi hA hK (hk.trans h₃) H₀ (h.away γ) hC hr
  exact three_costs (fun _ hf => hf) hw hA hK (hi.log_bounds (hb.scale_bounded h.pos) γ)
    (hu.trans h₃.quotient) hs (hi.ordinary_charge hA hK hs) ((h.band hb γ).spikes hb.dim H₀)

theorem RadialFactor.sufficient (h : RadialFactor d γ Λ) (hb : Angular d b)
    (hw : Radial W) (hk : Below (power 2) (K (beta d b) γ))
    (hu : Below W (quotientCost (K (beta d b) γ))) (H₀ : ℝ) :
    Controls {f : Density d | Gas H₀ f} (factored Λ b) W := by
  haveI : NeZero d := ⟨by have := hb.dim; omega⟩
  obtain ⟨m,c,hm,hc,hh⟩ := h.minor hb
  exact hh.controls hc ((hm.scaled hb).coupled_meas _) (h.factor_meas hb.meas)
    (fun _ hf => hf.meas) (hm.sufficient hb hw hk hu H₀)
end P23081.V3

