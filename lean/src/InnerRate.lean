import RadialSuffices
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def innerRate (Λ : ℝ → ℝ) := (Ioo (0:ℝ) 1).indicator Λ
def innerMass (d : ℕ) (Λ : ℝ → ℝ) := ∫⁻ y : Vel d, ENNReal.ofReal (innerRate Λ ‖y‖)

variable {Λ : ℝ → ℝ} {γ : ℝ}

lemma RadialFactor.inner_meas (h : RadialFactor d γ Λ) : Measurable (innerRate Λ) :=
  h.meas.indicator measurableSet_Ioo

lemma RadialFactor.inner_nn (h : RadialFactor d γ Λ) (r : ℝ) : 0 ≤ innerRate Λ r := by
  by_cases hr : r ∈ Ioo (0:ℝ) 1
  · rw [innerRate,indicator_of_mem hr]; exact (h.pos _ hr.1).le
  rw [innerRate,indicator_of_notMem hr]

lemma RadialFactor.inner_int [NeZero d] (h : RadialFactor d γ Λ) :
    Integrable (fun y : Vel d => innerRate Λ ‖y‖) := by
  apply (integrable_fun_norm_addHaar volume (f:=innerRate Λ)).mpr
  have hi := (integrable_indicator_iff measurableSet_Ioo).mpr h.finite
  apply (hi.integrableOn (s:=Ioi 0)).congr
  filter_upwards with r
  simp only [Vel,finrank_euclideanSpace_fin,smul_eq_mul,innerRate]
  by_cases hr : r ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hr,indicator_of_mem hr,mul_comm]
  rw [indicator_of_notMem hr,indicator_of_notMem hr,mul_zero]

lemma RadialFactor.inner_fin [NeZero d] (h : RadialFactor d γ Λ) :
    innerMass d Λ ≠ ⊤ := by
  rw [innerMass,← ofReal_integral_eq_lintegral_ofReal h.inner_int
    (Eventually.of_forall fun x => h.inner_nn _)]
  exact ENNReal.ofReal_ne_top
end P23081.V3

