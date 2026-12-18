import ExpEscape
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def gainTail (W : ℝ → ℝ) (f : Vel d → ℝ) (R : ℝ) :=
  ∫⁻ v in {v | R < ‖v‖} ∩ overLog f,
    ENNReal.ofReal (W ‖v‖ * f v * min (logRatio f v) (‖v‖^2))

variable {f : Vel d → ℝ} {a η γ R : ℝ} {b : ℝ → ℝ}

lemma scaled_share {v : Vel d} (hv : v ∈ overLog f) (hx : 1 ≤ ‖v‖) :
    ‖v‖^2 * share f v = min (logRatio f v) (‖v‖^2) := by
  rw [share,indicator_of_mem hv,mul_min_of_nonneg _ _ (sq_nonneg _),mul_one,
    mul_div_cancel₀ _ (by have h : 0 < ‖v‖ := (by linarith); positivity),min_comm]

lemma fund_gain (h : Angular d b) (γ : ℝ) (hη : 0 < η) (hu : η ≤ 2)
    (hf : Measurable f) (_hf' : ∀ v, 0 ≤ f v) (hR : 1 ≤ R) :
    fund (rawQ d (fun _ => b) (momentCost η) γ) R f (share f) =
      gainTail (gain (beta d b) γ η) f R := by
  rw [gainTail,← lintegral_indicator ((tailMeasSet R).inter (overLog_meas hf))]
  apply lintegral_congr; intro v
  by_cases hv : v ∈ overLog f
  swap
  · by_cases hr : R < ‖v‖ <;> simp [hotSlice,tailFn,hr,hv,share]
  by_cases hr : R < ‖v‖
  swap
  · simp [hotSlice,tailFn,hr]

  have hx := hR.trans hr.le
  have hp := (h.moment_profile γ hη hu).pos _ hx
  have hx' := zero_lt_one.trans_le hx
  have hmem : v ∈ {v | R < ‖v‖} := hr
  simp only [hotSlice,tailFn,indicator_of_mem hmem,indicator_of_mem (mem_inter hmem hv),
    wt,max_eq_right hx,dens]
  rw [← ENNReal.ofReal_mul (share_unit _ _).1,← ENNReal.ofReal_mul hp.le,
    raw_gain _ _ _ _ hx',← scaled_share hv hx]
  congr 1
  ring

theorem Angular.gain_tail (h : Angular d b) (γ : ℝ)
    (ha : 0 < a) (hη : 0 < η) (hu : η ≤ 2) (B : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {H₀ : ℝ} {f : Vel d → ℝ},
      expGas H₀ a η B f →
      gainTail (gain (beta d b) γ η) f R ≤ D * (diss (product γ b) f +
        normCost f (wt (rawA d (fun _ => b) γ))) := by
  obtain ⟨s,hs,K,hK,hk⟩ := h.family.moment_tail (h.profiles γ).1
    (h.moment_profile γ hη hu) ha hη hu B
  refine ⟨s,hs,K,hK,?_⟩
  intro H₀ f hf
  rw [← fund_gain h γ hη hu hf.1.meas hf.1.pos hs]
  exact hk hf

end P23081.V3

