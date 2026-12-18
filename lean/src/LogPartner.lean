import TailCharges
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def smallFactor : ℝ := 1/2048
def thermal (f : Vel d → ℝ) (v : Vel d) :=
  ENNReal.ofReal (2 * exp 1) * (dens f v + ENNReal.ofReal ((2*π)^2) *
    (ENNReal.ofReal (‖v‖^2) * dens f v))
def thermalCost (d : ℕ) :=
  ENNReal.ofReal (2 * exp 1) * (1 + ENNReal.ofReal ((2*π)^2) * d)

variable {f : Vel d → ℝ} {H₀ : ℝ} {t r θ : ℝ}

@[fun_prop] theorem thermal_meas (hf : Measurable f) : Measurable (thermal f) := by
  unfold thermal; fun_prop

theorem thermal_int (hf : Gas H₀ f) : (∫⁻ v, thermal f v) = thermalCost d := by
  unfold thermal thermalCost
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (dens_meas hf.meas),
    hf.massE,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hf.energyE]

theorem half_exp (_ht : 0 ≤ t) : t ≤ 2*exp (t/2) := by linarith [add_one_le_exp (t/2)]

lemma log_multiplier (ht : 0 ≤ t) (hu : t ≤ logCost r θ) :
    surcharge smallFactor t ≤ 2*exp 1 * (1+(r*θ)^2) := by
  have hh := exp_le_exp.mpr hu
  rw [logCost,exp_log (by positivity),← mul_pow] at hh
  refine (mul_le_mul_of_nonneg_right (half_exp ht) (exp_pos (1+smallFactor*t)).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*exp 1))
  rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  unfold smallFactor; linarith

theorem log_covered (f : Vel d → ℝ) (L : ℝ) : Covered logCost smallFactor L f (thermal f) := by
  intro r θ t hr ha _ ht hu y hy
  have he : 0 ≤ r*θ := mul_nonneg (by linarith) ha.1.le
  have hh := pow_le_pow_left₀ he ((div_le_iff₀ (by positivity : 0 < 2*π)).mp hy) 2
  rw [mul_comm ‖y‖,mul_pow (2*π)] at hh
  have hc := ENNReal.ofReal_le_ofReal ((log_multiplier ht hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (by positivity)))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_one] at hc
  refine (mul_le_mul_of_nonneg_right hc (zero_le (dens f y))).trans ?_
  exact le_of_eq (by unfold thermal; ring)

end P23081.V3

