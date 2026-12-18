import RadialGrowth
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {Λ b W : ℝ → ℝ} {γ H₀ : ℝ}

lemma RadialFactor.local_price (h : RadialFactor d γ Λ) (hb : Angular d b) :
    Speed.LocalPrice Λ (rawK d (scaleAngles b (factorRatio Λ γ)) γ) := by
  have ha := h.actual hb
  let T := ∫ θ, θ^2 ∂beta d b
  refine ⟨(h.price hb).profile (hb.profiles γ).2 (ha.rawK_meas _),
    ⟨max 1 T,le_max_left _ _,?_⟩⟩
  intro r hr hs
  rcases hr.eq_or_lt with hz|hp
  · subst r
    have hz : rawK d (scaleAngles b (factorRatio Λ γ)) γ 0 = 0 := by
      simp [rawK,J]
    rw [hz]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (h.inner_nn _)
  rw [h.cost hb hp,innerRate,indicator_of_mem (show r ∈ Ioo (0:ℝ) 1 from ⟨hp,hs⟩),mul_comm (Λ r)]
  apply mul_le_mul_of_nonneg_right _ (h.pos _ hp).le
  have hi := integral_mono ((log_charge d (fun _ => b)).int hb.family hp)
    (hb.second.const_mul (r^2))
    (fun _ => (log_charge d (fun _ => b)).upper hp)
  rw [integral_const_mul] at hi
  exact hi.trans ((mul_le_of_le_one_left hb.nonzero.le (pow_le_one₀ hr hs.le)).trans
    (le_max_right _ _))

theorem RadialFactor.necessary (h : RadialFactor d γ Λ) (hb : Angular d b)
    (hw : Radial W) (h₀ : 0 < H₀)
    (hc : Controls {f : Density d | Gas H₀ f} (factored Λ b) W) :
    Below (power 2) (K (beta d b) γ) ∧ Below W (quotientCost (K (beta d b) γ)) := by
  haveI : NeZero d := ⟨by have := hb.dim; omega⟩
  have ha := h.actual hb
  have he : lowerKernel (factored Λ b) (coupled γ (scaleAngles b (factorRatio Λ γ))) 1 := by
    intro r hr θ ht _
    rw [one_mul,factored,coupled,product,scaleAngles,factorRatio]
    split
    · exact le_of_eq (by field_simp)
    exact le_rfl
  have hl := he.controls zero_lt_one (h.factor_meas hb.meas) (ha.coupled_meas _)
    (fun _ hf => hf.meas) hc
  have hi := h.local_price hb
  obtain ⟨n,hn⟩ := Speed.price_bound (log_charge _ _) ha h hi
  obtain ⟨ht,hu⟩ := ordinary_necessary ha hi.toProfile hn hw h₀ hl
  have hk := (h.price hb).cmp.1.trans (hb.profiles γ).2.shift_cmp.1
  exact ⟨ht.trans hk,hu.trans hk.quotient⟩
end P23081.V3

