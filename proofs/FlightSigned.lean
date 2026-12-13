import FlightCurrent
open MeasureTheory Real Set
open scoped Classical
namespace P23081
variable {s k : ℕ} {d : ℝ}

theorem flightSigned (f : GasField) (d : ℝ) (k : ℕ) (r : ℝ) (x : GasTuple s)
    (i : Fin s) (w n : R3) :
    (flightRate f d k true r x i w n).toReal - (flightRate f d k false r x i w n).toReal =
      d^2 * (inner ℝ ((x i).2-w) n * rawTerm f d k (s+1) r (attachParticle d x i w n)) := by
  have hp : 0 ≤ d^2 * |inner ℝ ((x i).2-w) n| := by positivity
  simp only [flightRate,hitSign,if_true,Bool.false_eq_true,if_false,rawTerm]
  rcases lt_trichotomy (inner ℝ ((x i).2-w) n) 0 with hh|hh|hh
  · rw [if_neg (not_lt.mpr hh.le),if_pos hh,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,
      abs_of_neg hh,ENNReal.toReal_zero]
    ring
  · simp [hh]
  rw [if_pos hh,if_neg (not_lt.mpr hh.le),ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,
    abs_of_pos hh,ENNReal.toReal_zero]
  ring

theorem partnerFlightSigned (hd : 0 < d) (f : GasField) (r : ℝ) (x : GasTuple s)
    (i : Fin s) (j : Fin (k+1)) :
    partnerCurrent f d r x i j =
      ∫ w : R3, ∫ n, (flightRate f d k true r x i w n).toReal -
        (flightRate f d k false r x i w n).toReal ∂surface := by
  unfold partnerCurrent
  simp_rw [flightSigned,partnerMarginal hd]
end P23081
