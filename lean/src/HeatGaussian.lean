import HeatSwap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def heatKernel (κ : ℝ) (x : Vel d) := ‖x‖^κ * exp (-(1/12)*‖x‖^2)
def heatCloud (κ R : ℝ) (p : Phase d) :=
  (R⁻¹)^d * heatKernel κ (R⁻¹ • (p.1-p.2)) * exp (-(1/12)*‖p.2‖^2)
def heatMass (d : ℕ) (κ : ℝ) :=
  ENNReal.ofReal (∫ x : Vel d, heatKernel κ x) *
    ENNReal.ofReal (∫ y : Vel d, exp (-(1/12)*‖y‖^2))

variable {κ R : ℝ}

lemma heat_one_leg [NeZero d] (hk : -(d:ℝ) < κ) (hr : 0 < R) (y : Vel d) :
    (∫⁻ x : Vel d, ENNReal.ofReal ((R⁻¹)^d * heatKernel κ (R⁻¹ • (x-y)))) =
      ENNReal.ofReal (∫ x : Vel d, heatKernel κ x) := by
  have hp := inv_pos.mpr hr
  have hi : Integrable (heatKernel κ (d:=d)) :=
    gaussian_moment hk (by norm_num : (0:ℝ) < 1/12)
  have hm := Measure.integral_comp_smul_of_nonneg volume (heatKernel κ (d:=d)) R⁻¹ (hR:=hp.le)
  have hj := (integrable_comp_smul_iff volume _ hp.ne').mpr hi
  simp only [show Module.finrank ℝ (Vel d) = d by simp,smul_eq_mul] at hm
  rw [shifted_lint (show Measurable (fun x : Vel d =>
    ENNReal.ofReal ((R⁻¹)^d * heatKernel κ (R⁻¹ • x))) by unfold heatKernel; fun_prop) y,
    ← ofReal_integral_eq_lintegral_ofReal (hj.const_mul ((R⁻¹)^d))
      (Eventually.of_forall fun x => by unfold heatKernel; dsimp only; positivity),
    integral_const_mul,hm]
  congr 1; field_simp

theorem heat_cloud_int [NeZero d] (hk : -(d:ℝ) < κ) (hr : 0 < R) :
    (∫⁻ p : Phase d, ENNReal.ofReal (heatCloud κ R p)) = heatMass d κ := by
  have hm : Measurable (fun p : Phase d => ENNReal.ofReal (heatCloud κ R p)) := by
    unfold heatCloud heatKernel; fun_prop
  have hu := gauss_int (d:=d) (by norm_num : (0:ℝ)<1/12)
  rw [show (volume : Measure (Phase d)) = volume.prod volume from rfl,
    lintegral_prod_symm _ hm.aemeasurable,heatMass,ofReal_integral_eq_lintegral_ofReal hu
      (Eventually.of_forall fun _ => (exp_pos _).le),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro y
  rw [← heat_one_leg hk hr y,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro x
  rw [heatCloud,ENNReal.ofReal_mul (by unfold heatKernel; positivity)]
end P23081.V3

