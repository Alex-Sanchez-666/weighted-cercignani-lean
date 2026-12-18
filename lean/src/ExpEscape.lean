import MomentProfile
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {H₀ γ a η B R L : ℝ} {b : Kernel} {f : Vel d → ℝ}

def decayPay (a η R : ℝ) := ENNReal.ofReal (exp (-(a*R^η)))

lemma decayPay_lim (ha : 0 < a) (hη : 0 < η) :
    Tendsto (decayPay a η) atTop (𝓝 0) := by
  have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop hη).const_mul_atTop ha)
  simpa only [comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hh

lemma exp_markov (ha : 0 < a) (hη : 0 < η) (hR : 0 ≤ R) (hf : expGas H₀ a η B f) :
    offBall R (dens f) ≤ decayPay a η R * ENNReal.ofReal B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf.2 (zero_le _))
  rw [moment,decayPay,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro v
  by_cases hv : R < ‖v‖
  · simp only [tailFn,indicator_of_mem (show v ∈ {x | R < ‖x‖} from hv),dens,
      ← ENNReal.ofReal_mul (exp_pos _).le,← mul_assoc,← exp_add]
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_left (hf.1.pos _) (Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR hv.le hη.le) ha.le]))
  · simp [tailFn,hv]

theorem AngularFamily.expo_tight (a' : AngularFamily d b) (h : Profile (rawA d b γ))
    (ha : 0 < a) (hη : 0 < η) (B : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ N : ℕ, ∀ L R, admissibleL d L → 8*L ≤ R →
    ∀ {H₀ : ℝ} {f : Vel d → ℝ}, expGas H₀ a η B f →
    tailCost f (wt (rawA d b γ)) R ≤ price d C L * diss (coupled γ b) f +
      2*(C*4*(2*residualRate d N R + C*(decayPay a η (L/(4*π)) * ENNReal.ofReal B))) *
        normCost f (wt (rawA d b γ)) := by
  haveI : NeZero d := ⟨by have := a'.dim; omega⟩
  obtain ⟨C,_,hc,N,hN⟩ := h.weights d
  refine ⟨C,hc,N,?_⟩
  intro L R hL hR H₀ f hF
  have hf := hF.1
  obtain ⟨hl,hd,hld⟩ := hL
  have hk := path_tail a' γ (hN ⊤ L R hl hR) hc hl
    (by linarith : 8*bath d ≤ R) hR hld hf.meas hf.pos
    (h.cap_meas ⊤) (h.band_meas ⊤ L) (residual_meas _ _) (band_raw_bound d γ ⊤ hl)
  rw [residual_total,cap_top] at hk
  refine le_trans (le_mul_of_one_le_left' hf.bath_one) ?_
  rw [mul_assoc,mul_comm (slowMass f (bath d))]
  refine (mul_le_mul_of_nonneg_left hk (zero_le 2)).trans ?_
  unfold price
  rw [mul_add,← mul_assoc 2 (C*4*pathPrice d L),
    ← mul_assoc 2 (C*4*(2*residualRate d N R + C * escaped f L))]
  have hL' : 0 < L := by linarith
  have hh : escaped f L ≤ decayPay a η (L/(4*π)) * ENNReal.ofReal B :=
    exp_markov ha hη (by positivity) hF
  gcongr

end P23081.V3

