import ReversibleKL
open MeasureTheory Real Set Metric Filter
namespace P23081

noncomputable def excludedCoeff := √(2/π)/(4*π)*(π*4/3)
theorem excludedPos : 0 < excludedCoeff := by unfold excludedCoeff; positivity

theorem maxwellBall {d : ℝ} (hd : 0 ≤ d) (y : R3) :
    maxwellLaw.real (closedBall y d) ≤ excludedCoeff*d^3 := by
  let c := √(2/π)/(4*π)
  have hM (x : R3) : M x ≤ c := by
    have ht := Real.exp_le_one_iff.mpr (show -(‖x‖^2/2) ≤ 0 by nlinarith)
    exact mul_le_of_le_one_right (by unfold c; positivity : 0 ≤ c) ht
  have he : maxwellLaw.real (closedBall y d) = ∫ x in closedBall y d, M x := by
    rw [Measure.real,maxwellLaw,withDensity_apply _ measurableSet_closedBall,
      ← ofReal_integral_eq_lintegral_ofReal maxwellInt.integrableOn
        (Eventually.of_forall fun x => (Mpos x).le),
      ENNReal.toReal_ofReal (integral_nonneg fun x => (Mpos x).le)]
  rw [he]
  refine (setIntegral_mono_on maxwellInt.integrableOn (integrableOn_const (C := c) (isCompact_closedBall y d).measure_lt_top.ne)
    measurableSet_closedBall (fun x _ => hM x)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Measure.real,EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hd,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
  unfold c excludedCoeff
  ring

noncomputable def avoid {n : ℕ} (d : ℝ) (x : Fin n → R3) :=
  (⋃ i, closedBall (x i) d)ᶜ

theorem avoidMeas {n : ℕ} (d : ℝ) (x : Fin n → R3) : MeasurableSet (avoid d x) :=
  (MeasurableSet.iUnion fun _ => measurableSet_closedBall).compl

theorem avoidLower {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (x : Fin n → R3) :
    1 - n*(excludedCoeff*d^3) ≤ maxwellLaw.real (avoid d x) := by
  rw [avoid,measureReal_compl (MeasurableSet.iUnion fun _ => measurableSet_closedBall),
    measureReal_univ_eq_one]
  apply sub_le_sub_left
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => maxwellBall hd (x i))
end P23081
