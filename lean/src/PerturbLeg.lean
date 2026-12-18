import ShellToll
import PerturbJump
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def legRate (T : Vel d → ℝ) (p : Phase d) := T p.1 * (1+‖p.2‖)^2

def moves (g T : Vel d → ℝ) :=
  ∀ {p p' : Phase d} {r θ : ℝ}, Flight p p' r θ →
    (g p.1 - g p'.1)^2 ≤ unitCost r θ * (legRate T p + legRate T p')

def pairRate (T : Vel d → ℝ) (p : Phase d) := legRate T p + legRate T p.swap
def equil (p : Phase d) := maxwell p.1 * maxwell p.2

variable {p p' : Phase d} {r θ t : ℝ} {g T : Vel d → ℝ}

lemma equil_pos (p : Phase d) : 0 < equil p := mul_pos (maxwell_pos _) (maxwell_pos _)

lemma Flight.equil_eq (h : Flight p p' r θ) : equil p = equil p' := by
  unfold equil maxwell
  conv_lhs => rw [mul_mul_mul_comm,← exp_add]
  conv_rhs => rw [mul_mul_mul_comm,← exp_add]
  congr 2
  linarith [h.conserved]

lemma rate_pos (ht : ∀ x, 0 ≤ T x) (p : Phase d) : 0 ≤ pairRate T p := by
  have h (q : Phase d) : 0 ≤ legRate T q := mul_nonneg (ht _) (sq_nonneg _)
  exact add_nonneg (h _) (h _)

lemma equiv_toll (ht : ∀ x, 0 ≤ T x) (p : Phase d) :
    ENNReal.ofReal (equil p * pairRate T p) = tollPair T p := by
  have h (q : Phase d) : 0 ≤ legRate T q := mul_nonneg (ht _) (sq_nonneg _)
  have hu (q : Phase d) : tollLeg T q = ENNReal.ofReal (equil q * legRate T q) := by
    rw [tollLeg,← ENNReal.ofReal_mul (mul_nonneg (maxwell_pos _).le (ht _))]
    unfold bathWeight equil legRate
    congr 1
    ring
  rw [tollPair,hu,hu,show equil p.swap = equil p from mul_comm _ _, pairRate,mul_add,
    ENNReal.ofReal_add (mul_nonneg (equil_pos _).le (h _)) (mul_nonneg (equil_pos _).le (h _))]

end P23081.V3

