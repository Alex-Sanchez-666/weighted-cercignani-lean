import GaussianRemainder
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def TailSmall (B : Kernel) (U : (Vel d → ℝ) → ℝ → ℝ≥0∞) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 1 ≤ R ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ r : ℝ, R ≤ r → ∀ {H₀ : ℝ} {f : Vel d → ℝ}, Gas H₀ f → U f r ≤ C * diss B f + ε

def farMass (P : ℝ → ℝ) (f : Vel d → ℝ) (R : ℝ) :=
  offBall R (fun v => wt P ‖v‖ * dens f v)

variable {b : Kernel} {γ : ℝ} {P : ℝ → ℝ} {f : Vel d → ℝ} {R : ℝ}

lemma offBall_split (h : Profile P) (hf : Measurable f) (R : ℝ) :
    farMass P f R ≤ centerTail P f R + offBall R (envelope (d:=d) P) := by
  rw [center_expr _ hf,fund,offBall,← lintegral_add_left (f:=fun v => wt P ‖v‖ * hotSlice f R (hotLog f) v)
    ((h.wt_meas.comp measurable_norm).mul (hotSlice_meas hf R (hotLog_meas hf)))]
  apply lintegral_mono; intro v
  by_cases hv : R < ‖v‖
  swap
  · simp [tailFn,hv]
  simp only [tailFn,hotSlice,indicator_of_mem (show v ∈ {x | R < ‖x‖} from hv)]
  by_cases hu : v ∈ overRatio f
  · simp [hotLog,hu]
  · apply le_add_left
    unfold envelope
    apply mul_le_mul_of_nonneg_left _ (zero_le _)
    rw [mm,← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_of_not_gt hu)

theorem AngularFamily.k_tight (a : AngularFamily d b) (hA : Profile (rawA d b γ))
    (hK : Profile (rawK d b γ)) : TailSmall (coupled γ b) (farMass (d:=d) (rawK d b γ)) := by
  intro ε he
  haveI : NeZero d := ⟨by have := a.dim; omega⟩
  have he' := ENNReal.half_pos he.ne'
  obtain ⟨A,hA',r,_,hu⟩ := a.a_tail hA
  obtain ⟨δ,hδ,hδ'⟩ := small_coefficient hA' he'
  obtain ⟨R,hR,K,hK',hk⟩ := a.log_absorb hA hK (lt_min hδ zero_lt_one)
  obtain ⟨S,hs⟩ := eventually_atTop.1
    (ENNReal.tendsto_nhds_zero.mp (hK.envelope_decay (d:=d)) _ he')
  have hfin : min δ 1 ≠ ⊤ := ne_of_lt ((min_le_right _ _).trans_lt (by finiteness))
  refine ⟨max R S,le_max_of_le_left hR,K+min δ 1*A,by finiteness,?_⟩
  intro x hx H₀ f hf
  obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
  have hh : (∫⁻ v, coreFn r (devSq f) v) ≤ 2 := by
    rw [coreFn,lintegral_indicator (coreMeasSet r)]
    exact (setLIntegral_le_lintegral _ _).trans hf.deviation_bound
  have hi := (hu hf).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (zero_le _))
  have ha := (hk x hx₁ hf).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (zero_le _)))
  have hb : A*(min δ 1 + min δ 1) ≤ ε/2 := le_trans
    (mul_le_mul_of_nonneg_left (add_le_add (min_le_left _ _) (min_le_left _ _)) (zero_le _)) hδ'
  refine (offBall_split hK hf.meas x).trans ((add_le_add ha (hs x hx₂)).trans ?_)
  have hi' : A*(min δ 1 + min δ 1) + ε/2 ≤ ε :=
    (add_le_add hb le_rfl).trans (ENNReal.add_halves _).le
  refine le_trans ?_ (add_le_add le_rfl hi')
  exact le_of_eq (by ring)

end P23081.V3

