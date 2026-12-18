import SpatialMass
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}

theorem freeWeightForm (t : ℝ) (x : GasTuple s) :
    tupleDensity freeCloud t x =
      exp (s * (log cloudConst+1/2) - tupleWeight t x / 2) := by
  have he : tupleDensity freeCloud t x =
      exp (particleSum (freeLog t) (packSector s x)) :=
    (expRatio (p := gasSection freeCloud t) (fun _ => freePositive _ _ _) x).symm
  rw [he,freeLogSum]
  rfl

theorem tiltForm (a t : ℝ) (x : GasTuple s) :
    tiltTuple a t x =
      exp (s * (log cloudConst+1/2) - (1/2-a) * tupleWeight t x) := by
  rw [tiltTuple,freeWeightForm,← exp_add]
  congr 1; ring

theorem weightAttach (hd : 0 ≤ d) (ht : 0 ≤ t) (hn : ‖n‖ = 1)
    (x : GasTuple s) (i : Fin s) (w : R3) :
    tupleWeight t x + (1+‖w‖^2) ≤ tupleWeight t (attachParticle d x i w n) := by
  have hh := freeAttach hd ht hn x i w
  rw [freeWeightForm,freeWeightForm,cloudFormula,← exp_log cloudConstPos,
    ← exp_add,← exp_add,exp_le_exp,log_exp] at hh
  push_cast at hh
  unfold cloudY at hh
  linarith [sq_nonneg ‖(x i).1-d • n-t • w‖]

theorem tiltFree (a t r : ℝ) (x : GasTuple s) :
    tiltTuple a r (freeTrack t x r) = tiltTuple a t x := by
  rw [tiltForm,tiltForm]
  have he : tupleWeight r (freeTrack t x r) = tupleWeight t x :=
    Finset.sum_congr rfl fun i _ => weightTravel t r (x i)
  rw [he]

theorem tiltAttach (hd : 0 ≤ d) (ht : 0 ≤ t) (hn : ‖n‖ = 1) (ha : a ≤ 1/8)
    (x : GasTuple s) (i : Fin s) (w : R3) :
    tiltTuple a t (attachParticle d x i w n) ≤
      tiltTuple a t x * (spatialRadius * exp (-(3/8)*(1+‖w‖^2))) := by
  have hr : exp (log cloudConst + 1/2) ≤ spatialRadius := by
    rw [exp_add,exp_log cloudConstPos]
    have he : exp (1/2) ≤ 3 * exp (3/8) := by
      have hh := expIncrement (1/2)
      linarith [one_le_exp (by norm_num : (0:ℝ) ≤ 3/8),exp_pos (1/2)]
    refine (mul_le_mul_of_nonneg_left he cloudConstPos.le).trans ?_
    unfold spatialRadius gasRadius
    linarith [treeRadiusOne]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (exp_pos _).le)
    (tiltPos a t x).le)
  rw [tiltForm,tiltForm,← exp_add,← exp_add,exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left (weightAttach hd ht hn x i w)
    (show 0 ≤ 1/2-a by linarith),mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 1+‖w‖^2)]
end P23081
