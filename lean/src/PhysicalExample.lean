import FoldMoment
import WindowPolarMeasure
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def forwardPower (ν θ : ℝ) := θ^(-2-ν)

variable {ν θ : ℝ}

lemma forward_polar (hn : 0 ≤ ν) (ht : θ ∈ front) :
    (2/π)*θ^(-1-ν) ≤ folded (forwardPower ν) θ ∧
    folded (forwardPower ν) θ ≤ 2*θ^(-1-ν) := by
  have hp := ht.1
  have hi := Real.rpow_le_rpow_of_nonpos hp (by linarith [ht.2] : θ ≤ π-θ)
    (by linarith : -2-ν ≤ 0)
  have hs := (Real.sin_pos_of_mem_Ioo (front_sub ht)).le
  have hu : θ^(-1-ν) = θ^(-2-ν)*θ := by
    rw [← Real.rpow_add_one hp.ne']
    congr 1
    ring
  have hv : 0 < π-θ := by linarith [ht.2,pi_pos]
  rw [folded,forwardPower,forwardPower,hu,mul_left_comm (2/π),← mul_assoc 2]
  constructor
  · exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (Real.mul_le_sin hp.le ht.2)
      (by positivity) (by positivity)
  exact mul_le_mul (by linarith) (Real.sin_le hp.le) hs (by positivity)

lemma forward_bounds (hn : 0 ≤ ν) (ht : θ ∈ front) :
    0 < θ^2 * folded (forwardPower ν) θ ∧
    θ^2 * folded (forwardPower ν) θ ≤ 2*θ^(1-ν) := by
  have hp := ht.1
  obtain ⟨hi,hh⟩ := forward_polar hn ht
  refine ⟨mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hi),?_⟩
  have hu := second_low hp ν 1
  rw [one_mul,one_pow,one_mul] at hu
  rw [mul_comm,← hu,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

lemma forward_integrable (hn : 0 ≤ ν) (hu : ν < 2) :
    IntegrableOn (fun θ => θ^2 * folded (forwardPower ν) θ) front := by
  apply ((low_int hu (by positivity : (0:ℝ) ≤ π/2)).const_mul 2).mono'
  · unfold folded forwardPower
    fun_prop
  filter_upwards [ae_restrict_mem front_meas] with θ ht
  rw [Real.norm_eq_abs,abs_of_pos (forward_bounds hn ht).1]
  exact (forward_bounds hn ht).2

end P23081.V3

