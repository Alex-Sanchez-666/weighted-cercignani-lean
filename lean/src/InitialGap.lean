import ObstacleJoin
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
theorem CloudWindow.obstacleFactor (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hx : x ∈ permitted d s) :
    incomingSeries f d s 0 x = tupleDensity f 0 x *
      (initialEnsemble h e d).real (obstacleSet d x)ᶜ := by
  have hm := (obstacleMeas d x).compl
  have hi := (hw.startMeas d).indicator hm
  have he : factorialSeries d (startWeight f d) x =
      ENNReal.ofReal (tupleDensity f 0 x) * initialEnsemble h e d (obstacleSet d x)ᶜ := by
    rw [hw.startLaw hp,withDensity_apply _ hm,← lintegral_indicator hm,
      sectorVolume,poissonCloud,lintegral_sum_measure,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro k
    rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hi (packSectorMeas k),
      mul_left_comm (ENNReal.ofReal _),← lintegral_const_mul _ (show Measurable (fun a : GasTuple k => (obstacleSet d x)ᶜ.indicator (startWeight f d) (packSector k a)) from hi.comp (packSectorMeas k))]
    exact congrArg (poissonWeight (d^2)⁻¹ k * ·) (lintegral_congr fun y => hw.obstacleSplit hx y)
  rw [incomingZero,contactSeries,contactAtZero,he,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hw.tuplePositive (left_mem_Icc.mpr hw.time.pos.le) x).le]
  rfl

theorem CloudWindow.initialLoss (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hx : x ∈ permitted d s) :
    |incomingSeries f d s 0 x - tupleDensity f 0 x| ≤
      treeCap treeRadius treeSlope 0 (treeEnergy x) s * (s*excludedCoeff*d) := by
  haveI := hw.prepared hp
  let Q := preparation (perturb h e)
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := initialProb d Q
  have hz := left_mem_Icc.mpr hw.time.pos.le
  have hb : tupleDensity f 0 x ≤ treeCap treeRadius treeSlope 0 (treeEnergy x) s := by
    rw [hw.radialFactor x]
    refine (mul_le_of_le_one_right (hw.tuplePositive hz _).le ?_).trans (hw.centeredCap x)
    exact Finset.prod_le_one (fun _ _ => (exp_pos _).le) (fun i _ => exp_le_one_iff.mpr
      (by nlinarith [sq_nonneg ‖(x i).1‖]))
  rw [hw.obstacleFactor hp hx,measureReal_compl (obstacleMeas d x),show (initialEnsemble h e d).real univ = 1 by simp [Measure.real],mul_sub,
    mul_one,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg
      (mul_nonneg (hw.tuplePositive hz _).le measureReal_nonneg)]
  exact mul_le_mul hb (obstacleBound hd Q x) measureReal_nonneg (treeCapNonneg (zero_le_one.trans treeRadiusOne) _ _ _ _)

theorem CloudWindow.initialGap (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hx : x ∈ permitted d s) {y : GasTuple s} {a : ℝ} (ha : PositionGap a x y) :
    |coupledGap f d 0 x y| ≤ treeCap treeRadius treeSlope 0 (treeEnergy x) s *
      (s*excludedCoeff*d + s*(2*a)) := by
  rw [mul_add]
  exact (abs_sub_le _ (tupleDensity f 0 x) _).trans
    (add_le_add (hw.initialLoss hp hd hx) (hw.initialShift ha))
end P23081
