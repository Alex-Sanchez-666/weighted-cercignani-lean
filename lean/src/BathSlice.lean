import BudgetBound
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def partners (f : Vel d → ℝ) := {w | ‖w‖ ≤ bath d ∧ maxwell w ≤ 4*f w}
def retained (f : Vel d → ℝ) := (partners f).indicator (dens f)

variable {f : Vel d → ℝ} {H₀ : ℝ}

theorem partners_meas (hf : Measurable f) : MeasurableSet (partners f) :=
  (coreMeasSet _).inter (measurableSet_le maxwell_cont.measurable (measurable_const.mul hf))
@[fun_prop] theorem retained_meas (hf : Measurable f) : Measurable (retained f) :=
  (dens_meas hf).indicator (partners_meas hf)

theorem Gas.retained_mass (h : Gas H₀ f) :
    1 ≤ 2 * ∫⁻ w, retained f w := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  have hu : slowMass f (bath d) ≤ (∫⁻ w, retained f w) + ENNReal.ofReal (1/4) := by
    rw [← mul_one (ENNReal.ofReal _),← mm_mass (d:=d),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left (retained_meas h.meas)]
    apply lintegral_mono; intro w
    by_cases hw : ‖w‖ ≤ bath d
    · simp only [coreFn,indicator_of_mem (show w ∈ {x | ‖x‖ ≤ bath d} from hw)]
      by_cases hy : maxwell w ≤ 4*f w
      · simp only [retained,indicator_of_mem (show w ∈ partners f from ⟨hw,hy⟩)]
        exact le_self_add
      · refine le_add_left ?_
        rw [mm,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    · simp [coreFn,hw]
  have he : ENNReal.ofReal (1/2) ≤ ∫⁻ w, retained f w := by
    apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r:=1/4))).mp
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),show (1:ℝ)/2+1/4 = 3/4 by norm_num]
    exact h.bath_mass.trans hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (zero_le _))
  rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

end P23081.V3

