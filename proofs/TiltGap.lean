import TiltShift
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}

noncomputable def pairWeight (a t : ℝ) (x y : GasTuple s) :=
  tiltTuple a t x + tiltTuple a t y

theorem pairWeightPos (a t : ℝ) (x y : GasTuple s) : 0 < pairWeight a t x y :=
  add_pos (tiltPos _ _ _) (tiltPos _ _ _)

theorem pairWeightFree (a t r : ℝ) (x y : GasTuple s) :
    pairWeight a r (freeTrack t x r) (freeTrack t y r) = pairWeight a t x y := by
  simp only [pairWeight,tiltFree]

theorem pairWeightChild (hd : 0 ≤ d) (ht : 0 ≤ t) (hn : ‖n‖ = 1) (ha : a ≤ 1/8)
    (x y : GasTuple s) (i : Fin s) (w : R3) :
    pairWeight a t (attachParticle d x i w n) (attachParticle 0 y i w n) ≤
      pairWeight a t x y * (spatialRadius * exp (-(3/8)*(1+‖w‖^2))) := by
  unfold pairWeight
  rw [add_mul]
  exact add_le_add (tiltAttach hd ht hn ha _ _ _) (tiltAttach le_rfl ht hn ha _ _ _)

theorem CloudWindow.tiltGap (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hl : l ∈ Icc 1 (3/2:ℝ)) (hb : ∀ v, perturb h e v ≤ l)
    (ht : t ∈ Icc 0 T) (hu : t ≤ spatialWindow) (ha : log l + spatialSlope*t ≤ a)
    (hx : x ∈ deepDomain d s t) (y : GasTuple s) :
    |coupledGap f d t x y| ≤ pairWeight a t x y := by
  have hl' : l ∈ Icc 0 (3/2:ℝ) := ⟨zero_le_one.trans hl.1,hl.2⟩
  exact (abs_sub _ _).trans (add_le_add
    ((hw.spatialIncoming hp hd hl' hb ⟨ht.1,hu⟩ hx).trans (growingTilt hl.1 ht.1 ha x))
    ((hw.spatialProduct hl' hb ht hu y).trans (growingTilt hl.1 ht.1 ha y)))

theorem CloudWindow.tiltShift (hw : CloudWindow h T e A B f)
    (hl : 1 ≤ l) (hp : ∀ v, perturb h e v ≤ l) (ha : log l < a)
    (hxy : PositionGap b x y) (hb : b ∈ Icc 0 1) :
    tupleDensity f 0 x - tupleDensity f 0 y ≤ b*(a-log l)⁻¹ * tiltTuple a 0 x := by
  rw [mul_assoc]
  refine (hw.shiftLoss hxy hb).trans (mul_le_mul_of_nonneg_left ?_ hb.1)
  exact (mul_le_mul_of_nonneg_left ((hw.spatialStart hp x).trans (spatialTilt hl le_rfl 0 x))
    ((treeEnergyNonneg x).trans (energyWeight _ _))).trans (tiltAbsorb ha _ _)

theorem CloudWindow.tiltStart (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hl : 1 ≤ l) (hh : ∀ v, perturb h e v ≤ l) (ha : log l < a)
    (hx : x ∈ permitted d s) (hxy : PositionGap b x y) (hb : b ∈ Icc 0 1) :
    |coupledGap f d 0 x y| ≤ (s*excludedCoeff*d + b*(a-log l)⁻¹) * pairWeight a 0 x y := by
  haveI := hw.prepared hp
  let Q := preparation (perturb h e)
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := initialProb d Q
  have hu := (hw.spatialStart hh x).trans (spatialTilt hl ha.le 0 x)
  have hv : 0 ≤ b*(a-log l)⁻¹ := mul_nonneg hb.1 (inv_nonneg.mpr (sub_nonneg.mpr ha.le))
  have hi : |incomingSeries f d s 0 x - tupleDensity f 0 x| ≤
      s*excludedCoeff*d * pairWeight a 0 x y := by
    rw [hw.obstacleFactor hp hx,measureReal_compl (obstacleMeas d x),
      show (initialEnsemble h e d).real univ = 1 by simp [Measure.real],mul_sub,mul_one,
      sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg
        (mul_nonneg (hw.tuplePositive (left_mem_Icc.mpr hw.time.pos.le) _).le measureReal_nonneg),mul_comm]
    exact mul_le_mul (obstacleBound hd Q x) (hu.trans (le_add_of_nonneg_right (tiltPos a 0 y).le))
      (hw.tuplePositive (left_mem_Icc.mpr hw.time.pos.le) _).le (by have := excludedPos; positivity)
  rw [add_mul]
  refine (abs_sub_le _ (tupleDensity f 0 x) _).trans (add_le_add hi ?_)
  rw [pairWeight,mul_add]
  exact abs_le.mpr ⟨by linarith [hw.tiltShift hl hh ha hxy.symm hb,mul_nonneg hv (tiltPos a 0 x).le],
    by linarith [hw.tiltShift hl hh ha hxy hb,mul_nonneg hv (tiltPos a 0 y).le]⟩
end P23081
