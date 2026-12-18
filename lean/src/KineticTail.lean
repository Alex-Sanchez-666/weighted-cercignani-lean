import PlainTransfer
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {γ : ℝ}

theorem AngularFamily.k_tail (a : AngularFamily d b) (hA : Profile (rawA d b γ))
    (hK : Profile (rawK d b γ)) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ D : ℝ≥0∞, D ≠ ⊤ ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ {H₀ : ℝ} {f : Vel d → ℝ}, Gas H₀ f →
    farMass (rawK d b γ) f R ≤
      D * (diss (coupled γ b) f + farMass (rawA d b γ) f (R/8)) := by
  obtain ⟨L,hL⟩ := (eventually_L d).exists
  obtain ⟨C,_,hC,N,hN⟩ := hA.weights d
  obtain ⟨K,_,hK',hk⟩ := hK.close_real
  let U := toll d (ENNReal.ofReal (2/smallFactor))
  have hu : U ≠ ⊤ := toll_fin a.dim ENNReal.ofReal_ne_top
  have hm : thermalCost d ≠ ⊤ := by unfold thermalCost; finiteness
  refine ⟨8*L,by linarith [hL.1],2*K*(U+(ENNReal.ofReal (L^2)*C + C*thermalCost d)),by finiteness,?_⟩
  intro R hR H₀ f hf
  have ht := plain_meas hA hf.meas R
  have gi := outer_meas ht (dens_meas hf.meas)
  have go := outer_meas ht (thermal_meas hf.meas)
  have hh := (plain_budget a hL hR hf.pos (hN ⊤ L R hL.1 hR)).bound a (log_charge d b) hf.meas
    (burnt_meas hf.meas R measurable_const) (measurable_const.mul gi) (measurable_const.mul go)
  have hlo := hf.fund_lower (g:=fun _ => 1) measurable_const (by linarith [hL.2.1]) hK hK' hk
  have he : hotSlice f R (fun _ => 1) = tailFn R (dens f) := by simp [hotSlice]
  rw [fund,he] at hlo
  have he' : (∫⁻ v, wt (rawK d b γ) ‖v‖ * tailFn R (dens f) v) = farMass (rawK d b γ) f R := by
    apply lintegral_congr; intro v
    by_cases hv : R < ‖v‖ <;> simp [tailFn,hv]
  rw [he'] at hlo

  unfold plainIn plainOut at hh
  rw [lintegral_const_mul _ gi,lintegral_const_mul _ go,
    outer_int ht (dens_meas hf.meas),outer_int ht (thermal_meas hf.meas),
    hf.massE,mul_one,thermal_int hf] at hh
  refine hlo.trans ((mul_le_mul_of_nonneg_left hh (zero_le _)).trans ?_)
  change 2*K*(U*diss (coupled γ b) f + (ENNReal.ofReal (L^2)*C*farMass (rawA d b γ) f (R/8)
    + C*(farMass (rawA d b γ) f (R/8) * thermalCost d))) ≤ _
  rw [mul_assoc (2*K) (U+_),add_mul (a:=U),add_mul (a:=ENNReal.ofReal (L^2)*C),
    mul_comm (farMass _ _ _) (thermalCost d),← mul_assoc C (thermalCost d)]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left le_self_add (zero_le _))
    (add_le_add (mul_le_mul_of_nonneg_left le_add_self (zero_le _))
      (mul_le_mul_of_nonneg_left le_add_self (zero_le _)))) (zero_le _)

end P23081.V3

