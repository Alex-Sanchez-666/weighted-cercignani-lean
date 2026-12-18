import SingleFlight
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : Vel d → ℝ} {F U : Phase d → ℝ} {b q : Kernel}

lemma CoversLoss.single (h : CoversLoss f F U q) (hq : Charge d b q) (γ : ℝ)
    (v : Vel d) (r : Radius) (k σ : Dir d) :
    ENNReal.ofReal (coupled γ b r.val (arc (k,σ))) *
    incLoss f F (state v r.val k,state v r.val σ) ≤
    ENNReal.ofReal (tariff b q γ r.val (arc (k,σ))) *
    ENNReal.ofReal (U (state v r.val k)) := by
  have hr : 0 < r.val := r.property
  by_cases ht : arc (k,σ) ≤ π/2
  swap
  · simp [coupled,product,ht]
  rcases (arc_range k σ).1.eq_or_lt with e|e
  · obtain rfl := arc_equal e.symm
    simp [incLoss,supporting]
  have ha : arc (k,σ) ∈ front := ⟨e,ht⟩
  rw [coupled,product,if_pos ht,tariff,if_pos ha,
    show r.val^γ * (q r.val (arc (k,σ)) * b r.val (arc (k,σ))) =
      q r.val (arc (k,σ)) * (r.val^γ * b r.val (arc (k,σ))) by ring,
    ENNReal.ofReal_mul (hq.pos hr),mul_comm (ENNReal.ofReal (q _ _)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  rw [← ENNReal.ofReal_mul (hq.pos hr)]
  unfold incLoss
  split
  · next hx => exact ENNReal.ofReal_le_ofReal (h (flight_of_state v r k σ ha) hx)
  · exact zero_le _

lemma CoversLoss.bound (h : CoversLoss f F U q) (ha : AngularFamily d b) (hq : Charge d b q)
    (γ : ℝ) (hf : Measurable f) (hF : Measurable F) (hU : Measurable U) :
    debit (coupled γ b) f F ≤ area d * invoice (rawQ d b q γ) (fun p => ENNReal.ofReal (U p)) := by
  haveI : NeZero d := ⟨by have := ha.dim; omega⟩
  have hm : Measurable (fun z : Event d => ENNReal.ofReal (U z.1)) :=
    (hU.comp measurable_fst).ennreal_ofReal
  rw [← hq.integrate ha γ hU.ennreal_ofReal,debit,
    collisions_polar (ha.coupled_meas γ) (incLoss_meas hf hF),
    collisions_polar (hq.tariff_meas ha γ) hm]
  refine lintegral_mono fun v => lintegral_mono fun r => lintegral_mono fun p => ?_
  exact h.single hq γ v r p.1 p.2

end P23081.V3

