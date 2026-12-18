import ChargeTransfer
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ} {f : Vel d → ℝ} {H₀ L R : ℝ} {C : ℝ≥0∞} {B : Vel d → ℝ≥0∞}

@[fun_prop] lemma reinvest_meas (hP : Profile P) (hf : Measurable f)
    (hb : Measurable B) (C : ℝ≥0∞) (N : ℕ) (R : ℝ) :
    Measurable (reinvest P f B C N R) := by
  have := hP.wt_meas; unfold reinvest; fun_prop

@[fun_prop] lemma upfront_meas (hP : Profile P) (hf : Measurable f)
    (C : ℝ≥0∞) (L R : ℝ) : Measurable (upfront P f C L R) := by
  have := hP.wt_meas; unfold upfront; fun_prop

lemma tailCost_expr (f : Vel d → ℝ) (W : ℝ → ℝ≥0∞) (R : ℝ) :
    (∫⁻ v, tailFn R (weighted f W) v) = tailCost f W R := by
  rw [tailFn,lintegral_indicator (tailMeasSet R)]; rfl

theorem upfront_int (hP : Profile P) (hf : Gas H₀ f) (C : ℝ≥0∞) (L R : ℝ) :
    (∫⁻ p, upfront P f C L R p) =
      ENNReal.ofReal (4*L^2) * C * tailCost f (wt P) R := by
  have hu := tailFn_meas R (weighted_meas hf.meas hP.wt_meas)
  unfold upfront
  rw [lintegral_const_mul _ (outer_meas hu (dens_meas hf.meas)),
    outer_int hu (dens_meas hf.meas),hf.massE,mul_one,tailCost_expr]

theorem reinvest_int [NeZero d] (hP : Profile P) (hf : Measurable f)
    (hb : Measurable B) (C : ℝ≥0∞) (N : ℕ) (R : ℝ) :
    (∫⁻ p, reinvest P f B C N R p) =
      8 * (C * (tailCost f (wt P) (R/8) * ∫⁻ v, B v) +
        broadRate d N R * normCost f (wt P)) := by
  have hw := weighted_meas hf hP.wt_meas
  have hu := tailFn_meas (R/8) hw
  have hh := outer_meas hu hb
  have hi := outer_meas (broad_meas N R) hw
  unfold reinvest
  rw [lintegral_const_mul _ ((measurable_const.mul hh).add hi),
    lintegral_add_left (measurable_const.mul hh),lintegral_const_mul _ hh,
    outer_int hu hb,outer_int (broad_meas N R) hw,broad_total,tailCost_expr,normCost]

end P23081.V3

