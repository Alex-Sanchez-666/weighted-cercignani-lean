import ProfileAlgebra
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def wpIndex (ν p η : ℝ) := min (2-η) ((2-ν)*max (1-η/2) p)
def wpCritical (ν p : ℝ) := min 2 (max 1 p * (2-ν))

variable {ν p η γ : ℝ} {χ : ℝ → ℝ}

lemma wp_index_eq (ν p η γ : ℝ) :
    γ+η + max 0 (windowIndex ν p (1-η/2)) = γ+2-wpIndex ν p η := by
  simp only [wpIndex,windowIndex,min_def,max_def]
  split_ifs <;> linarith

lemma wp_critical_eq (ν p γ : ℝ) :
    γ + max 0 (windowIndex ν p 1) = γ+2-wpCritical ν p := by
  simp only [wpCritical,windowIndex,min_def,max_def]
  split_ifs <;> linarith

lemma Window.count_rate (h : Window d ν p χ) (γ : ℝ) :
    RayCmp (rawA d (windowB d ν p χ) γ) (power (γ+2-wpCritical ν p)) := by
  have hi := (h.rate V3.count_rate (by norm_num : (0:ℝ) ≤ 1)).chain
    (ray_max (windowIndex ν p 1))
  have hj := (hi.ramp γ).chain (ray_powers _ _)
  rw [wp_critical_eq] at hj
  apply RayCmp.chain _ hj
  apply RayCmp.same
  intro x _
  simp only [rawA,ramp,wpMean,count_value,Real.rpow_one]

lemma Window.log_rate (h : Window d ν p χ) (γ : ℝ) :
    RayCmp (rawK d (windowB d ν p χ) γ)
      (ramp γ (fun x => logRate x + x^(windowIndex ν p 1))) := by
  have hi := (h.rate V3.log_rate (by norm_num : (0:ℝ) ≤ 1)).ramp γ
  unfold wpMean wpRate at hi
  simp only [log_value,Real.rpow_one] at hi
  exact hi

lemma Window.moment_rate (h : Window d ν p χ) (γ : ℝ) (he : η ≤ 2) :
    RayCmp (rawQ d (windowB d ν p χ) (momentCost η) γ) (power (γ+2-wpIndex ν p η)) := by
  have hi := (h.rate V3.count_rate (show 0 ≤ 1-η/2 by linarith)).chain
    (ray_max (windowIndex ν p (1-η/2)))
  have hj := (hi.ramp (γ+η)).chain (ray_powers _ _)
  rw [wp_index_eq] at hj
  apply RayCmp.chain _ hj
  apply RayCmp.same
  intro r hr
  have hp := zero_lt_one.trans_le hr
  rw [raw_gain _ _ _ _ hp,gain,ramp,wpMean,count_value,
    ← mul_assoc,← Real.rpow_two r,← Real.rpow_add hp,show (2:ℝ)+(γ+η-2)=γ+η by ring]

end P23081.V3

