import TraceBound
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open OrthogonalSpace
open scoped OrthogonalSpace
variable {F : Phase d → ℝ} {θ : ℝ}

lemma classical_cont (hf : ContDiff ℝ 1 F) (i j : Fin d) :
    Continuous (classicalField F i j) :=
  (hf.continuous_fderiv le_rfl).clm_apply (generator_cont _ _)

lemma classical_meas (hf : ContDiff ℝ 1 F) : Measurable (fieldCost (classicalField F)) :=
  Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((classical_cont hf i j).measurable.pow_const _).ennreal_ofReal

def circleCost (F : Phase d → ℝ) (v : Vel d) (r : ℝ) :=
  ∫⁻ k, fieldCost (classicalField F) (state v r k) ∂surf d

lemma trace_average (c : GreatCircle d) (v : Vel d) (r : ℝ)
    (hf : ContDiff ℝ 1 F) (ht : 0 < θ) :
    surf d univ * c.energy (F ∘ state v r) θ ≤
      ENNReal.ofReal (θ^2) * circleCost F v r := by
  have hm := (classical_meas hf).comp (trace_cont c v r).measurable
  have hg := (classical_meas hf).comp (state_cont_right v r).measurable
  refine (mul_le_mul_of_nonneg_left (lintegral_mono (μ:=spins d)
    (fun Q => trace_bound c Q v r hf ht)) (zero_le (surf d univ))).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap
      (f:=fun Q x => fieldCost (classicalField F) (traceCircle c Q v r x))
      hm.aemeasurable,mul_left_comm,← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  have he (x : ℝ) : surf d univ * (∫⁻ Q,
      fieldCost (classicalField F) (traceCircle c Q v r x) ∂spins d) = circleCost F v r :=
    turn_total hg (c.atAngle x)
  simp_rw [he]
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero,ENNReal.ofReal_pow ht.le]
  exact le_of_eq (by ring)

end P23081.V3

