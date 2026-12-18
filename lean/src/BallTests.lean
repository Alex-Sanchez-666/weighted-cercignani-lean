import GasAnchor
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric

def testBall (x : Vel d) (s : ℝ) := (closedBall x s).indicator (fun _ => (1:ℝ))
def localMean (s : ℝ) (f : Vel d → ℝ) (x : Vel d) := ∫ y in closedBall x s, f y
def ballVol (d : ℕ) (s : ℝ) := (volBall d s).toReal
variable {x y : Vel d} {s : ℝ} {u v : Vel d → ℝ}

lemma ballVol_pos (d : ℕ) (hs : 0 < s) : 0 < ballVol d s :=
  ENNReal.toReal_pos (volBall_pos d hs).ne' (volBall_fin _ _)

lemma ballVol_ofReal (d : ℕ) (s : ℝ) : ENNReal.ofReal (ballVol d s) = volBall d s :=
  ENNReal.ofReal_toReal (volBall_fin _ _)

lemma testBall_sq (x : Vel d) (s : ℝ) : SqInt (testBall x s) :=
  SqInt.of_mem (measurable_const.indicator measurableSet_closedBall)
    (memLp_indicator_const 2 measurableSet_closedBall _ (Or.inr measure_closedBall_lt_top.ne))

lemma testBall_mass (x : Vel d) (s : ℝ) : mass2 (testBall x s) = ballVol d s := by
  have he : (fun y => (testBall x s y)^2) = testBall x s := by
    ext y
    by_cases hy : y ∈ closedBall x s <;> simp [testBall,hy]
  rw [mass2,he,testBall,integral_indicator measurableSet_closedBall,setIntegral_const,
    Measure.real,volBall_center,smul_eq_mul,mul_one]; rfl

lemma test_mul (u : Vel d → ℝ) (x : Vel d) (s : ℝ) :
    (fun y => u y * testBall x s y) = (closedBall x s).indicator u := by
  ext y; by_cases hy : y ∈ closedBall x s <;> simp [testBall,hy]

lemma SqInt.ball_int (h : SqInt u) (x : Vel d) (s : ℝ) :
    IntegrableOn u (closedBall x s) := by
  have hh := h.prod_int (testBall_sq x s)
  rw [test_mul,integrable_indicator_iff measurableSet_closedBall] at hh
  exact hh

lemma SqInt.mean_bound (h : SqInt u) (s : ℝ) (x : Vel d) :
    |localMean s u x| ≤ √(mass2 u) * √(ballVol d s) := by
  have hh := h.cauchy (testBall_sq x s)
  rw [pair2,test_mul,integral_indicator measurableSet_closedBall,testBall_mass] at hh
  exact hh

lemma localMean_sub (hu : SqInt u) (hv : SqInt v) (s : ℝ) (x : Vel d) :
    localMean s (u-v) x = localMean s u x - localMean s v x :=
  integral_sub (hu.ball_int x s) (hv.ball_int x s)


end P23081.V3

