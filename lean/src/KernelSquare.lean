import KernelLocal
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
open scoped ContDiff
variable {e : ℝ} {p : Phase d}

variable {F : Phase d → ℝ} {H : LandField d}

lemma kernel_jensen (he : 0 < e) (g : Phase d → ℝ) (p : Phase d) :
    ENNReal.ofReal ((regularize he g p)^2) ≤
      ∫⁻ x, ENNReal.ofReal (phaseKernel he (p-x)) * ENNReal.ofReal ((g x)^2) := by
  have hi : Integrable (fun x => phaseKernel he (p-x)) :=
    integrable_of_integral_eq_one (kernel_shift he p)
  have h := quadratic_integral hi (fun _ => kernel_pos he _) (by rw [kernel_shift]; norm_num) g
  rw [kernel_shift,ENNReal.ofReal_one,one_mul] at h
  simpa only [regularize,mul_comm (g _)] using h

lemma field_jensen (he : 0 < e) (hf : LocallyIntegrable F) (h : LandRep F H)
    (hp : 4*e < radius p) :
    fieldCost (classicalField (regularize he F)) p ≤
      ∫⁻ x, ENNReal.ofReal (phaseKernel he (p-x)) * fieldCost H x := by
  have hm (i j : Fin d) : Measurable (fun x =>
      ENNReal.ofReal (phaseKernel he (p-x)) * ENNReal.ofReal ((H i j x)^2)) :=
    (kernel_test he p).continuous.measurable.ennreal_ofReal.mul
      ((h.meas _ _).pow_const _).ennreal_ofReal
  unfold fieldCost
  simp_rw [kernel_identity he hf h hp,Finset.mul_sum]
  rw [lintegral_finset_sum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ => hm i j))]
  apply Finset.sum_le_sum; intro i _
  rw [lintegral_finset_sum _ (fun j _ => hm i j)]
  exact Finset.sum_le_sum fun j _ => kernel_jensen he (H i j) p

lemma kernel_price (he : 0 < e) (hf : LocallyIntegrable F) (h : LandRep F H)
    (hp : 4*e < radius p) {γ Γ : ℝ} (hg : γ ∈ Icc 0 Γ) :
    kinetic γ (radius p) * fieldCost (classicalField (regularize he F)) p ≤
    ENNReal.ofReal (2^Γ) * ∫⁻ x, ENNReal.ofReal (phaseKernel he (p-x)) *
      (kinetic γ (radius x) * fieldCost H x) := by
  refine (mul_le_mul_of_nonneg_left (field_jensen he hf h hp) (zero_le _)).trans ?_
  rw [← lintegral_const_mul' _ _ (show kinetic γ _ ≠ ⊤ from ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro x
  dsimp only
  by_cases hx : x ∈ closedBall p e
  · refine (mul_le_mul_of_nonneg_right (angular_near hp hx hg) (zero_le _)).trans ?_
    exact le_of_eq (by ring)
  rw [mem_closedBall,dist_eq_norm_sub',not_le] at hx
  simp [kernel_outer he hx.le]

end P23081.V3

