import WpWeight
import WpProfiles
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν p γ η : ℝ} {χ : ℝ → ℝ}

lemma quotient_power (p : ℝ) : Comparable (quotientCost (power p)) (power (p-2)) := by
  apply Comparable.same
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [quotientCost,power,power,Real.rpow_sub hx,Real.rpow_two]

lemma Window.weight_model (h : Window d ν p χ) (γ : ℝ) :
    Comparable (quotientCost (rawK d (windowB d ν p χ) γ)) (wpModel γ ν p) := by
  have hi := (h.log_rate γ).cmp
  have he := wp_critical_eq ν p γ
  by_cases ht : wpCritical ν p < 2
  · have hp : 0 < windowIndex ν p 1 := by
      by_contra! hh
      rw [max_eq_left hh] at he; linarith
    have hh := (hi.chain ((growth_log _ hp).cmp.ramp γ)).chain (ramp_power _ _)
    rw [max_eq_right hp.le] at he
    rw [he] at hh
    have hj := hh.quot.chain (quotient_power _)
    rw [wpModel,if_pos ht]
    rw [show γ+2-wpCritical ν p-2=γ-wpCritical ν p by ring] at hj
    exact hj
  have hu : wpCritical ν p = 2 := le_antisymm (min_le_left _ _) (le_of_not_gt ht)
  rw [hu] at he
  have hn : windowIndex ν p 1 ≤ 0 := by linarith [le_max_right (0:ℝ) (windowIndex ν p 1)]
  rw [wpModel,if_neg ht,hu]
  exact (hi.chain ((steady_log _ hn).cmp.ramp γ)).quot.chain (ramp_quot _ _)

lemma Window.eval_weight (h : Window d ν p χ) (γ : ℝ) :
    Comparable (quotientCost (rawK d (windowB d ν p χ) γ)) (windowWeight γ ν p) :=
  (h.weight_model γ).chain ⟨(wp_weight γ ν p).2,(wp_weight γ ν p).1⟩

lemma Window.eval_expo (h : Window d ν p χ) (γ : ℝ) (he : η ≤ 2) :
    Comparable (quotientCost (rawQ d (windowB d ν p χ) (momentCost η) γ))
      (power (γ-wpIndex ν p η)) := by
  have hi := (h.moment_rate γ he).cmp.quot.chain (quotient_power _)
  rwa [show γ+2-wpIndex ν p η-2=γ-wpIndex ν p η by ring] at hi

end P23081.V3

