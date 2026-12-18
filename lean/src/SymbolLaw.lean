import WindowSymbol
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def windowSymbol (d : ℕ) (γ ν p : ℝ) (χ : ℝ → ℝ) (r : ℝ) :=
  ∫ θ in front, stepLog (r*θ) * coupled γ (windowB d ν p χ) r θ * sin θ^(d-2)

variable {ν p γ r : ℝ} {χ : ℝ → ℝ}

lemma Window.symbol_eq (h : Window d ν p χ) (hr : 0 < r) (γ : ℝ) :
    windowSymbol d γ ν p χ r = r^γ * angularValue (beta d (windowB d ν p χ r)) stepLog r := by
  rw [windowSymbol,angular_field (h.angular hr),← integral_const_mul]
  apply setIntegral_congr_fun front_meas
  intro θ ht
  dsimp only
  rw [coupled,product,if_pos ht.2,polarField,polarWeight]
  ring

theorem Window.symbol (h : Window d ν p χ) (γ : ℝ) :
    Comparable (windowSymbol d γ ν p χ) (fun r => r^2 * windowWeight γ ν p r) := by
  have hh : Comparable (windowSymbol d γ ν p χ) (rawK d (windowB d ν p χ) γ) := by
    constructor
    · refine ⟨3,by norm_num,?_⟩
      filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      rw [h.symbol_eq hs,rawK,mul_left_comm 3]
      exact mul_le_mul_of_nonneg_left (step_int (h.angular hs) _).1 (by positivity)
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [h.symbol_eq hs,rawK,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (step_int (h.angular hs) _).2 (by positivity)
  apply hh.chain
  have hi := (h.eval_weight γ).ramp 2
  refine Comparable.chain ?_ (hi.chain ?_)
  · apply Comparable.same
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [ramp,Real.rpow_two,quotientCost,mul_div_cancel₀ _ (by positivity)]
  · apply Comparable.same
    filter_upwards with s
    rw [ramp,Real.rpow_two]

end P23081.V3

