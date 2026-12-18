import ColdProfile
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : Vel d → ℝ} {P : ℝ → ℝ} {H₀ R A : ℝ}

lemma hot_set_meas (h : Measurable f) (R : ℝ) :
    MeasurableSet ({v | R < ‖v‖} ∩ overRatio f) :=
  (tailMeasSet _).inter (measurableSet_lt (by fun_prop) h)

lemma hot_point (h : Gas H₀ f) (hR : 1 ≤ R) (hA : 0 < A)
    (hh : ∀ r ≥ R, r^2 ≤ A * P r)
    (v : Vel d) (hv : v ∈ {v | R < ‖v‖} ∩ overRatio f) :
    energyError f v ≤ ENNReal.ofReal (4*A) * (wt P ‖v‖ * dens f v) := by
  have hr : R ≤ ‖v‖ := le_of_lt hv.1
  have hb := hR.trans hr
  have h1 : 1 ≤ ‖v‖^2 := one_le_pow₀ hb
  have hf : maxwell v ≤ f v := (le_mul_of_one_le_left (maxwell_pos v).le h1).trans (le_of_lt hv.2)
  have hd := (devSq_le h.pos v).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hf))
  have hw := hh _ hr
  rw [energyError,wt,max_eq_right hb]
  change devSq f v ≤ dens f v + dens f v at hd
  rw [← two_mul] at hd
  refine (mul_le_mul_of_nonneg_left hd (zero_le _)).trans ?_
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*A),
    show ENNReal.ofReal (weight2 v)*2 = ENNReal.ofReal (weight2 v*2) by
      rw [ENNReal.ofReal_mul (weight2_pos _).le]; norm_num]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  apply ENNReal.ofReal_le_ofReal
  have hr' : (1 + ‖v‖ ^ 2) * 2 ≤ (4:ℝ) * A * P ‖v‖ := by nlinarith only [hw,h1]
  exact hr'

lemma hot_budget (h : Gas H₀ f) (hR : 1 ≤ R) (hA : 0 < A) (hh : ∀ r ≥ R, r^2 ≤ A * P r) :
    (∫⁻ v in {v | R < ‖v‖} ∩ overRatio f, energyError f v) ≤
      ENNReal.ofReal (4*A) * centerTail P f R := by
  rw [centerTail,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' (hot_set_meas h.meas R) (hot_point h hR hA hh)

end P23081.V3

