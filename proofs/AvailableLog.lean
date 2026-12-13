import FewSamples
open MeasureTheory Real Set Filter Metric
namespace P23081
theorem overlapBounds {d : ℝ} (hd : 0 ≤ d) :
    overlapMass d ∈ Icc 0 (excludedCoeff*d^3) := by
  refine ⟨integral_nonneg fun _ => measureReal_nonneg,?_⟩
  have hu := integral_mono (ballProbInt d) (integrable_const (excludedCoeff*d^3))
    (fun x => maxwellBall hd x)
  simpa [overlapMass] using hu

theorem availableDouble {d : ℝ} (hd : 0 ≤ d) (n : ℕ)
    (hn : n*(excludedCoeff*d^3) ≤ 1/2) : available d (n-1) ≤ 2*available d n := by
  cases n with
  | zero => simp [availableZero]
  | succ k =>
    rw [Nat.succ_sub_one]
    have hi : 0 ≤ available d k := measureReal_nonneg
    have hu : 0 ≤ excludedCoeff*d^3 := mul_nonneg excludedPos.le (by positivity)
    push_cast at hn
    linarith [mul_le_mul_of_nonneg_left hn hi,mul_nonneg hi hu,(availableBounds hd k).1]

theorem availableStep {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    available d (n+1) ≤ available d n * (1 - n*overlapMass d + 4*n^2*pairPenalty d) := by
  have hb := overlapBounds hd
  have hp : 0 ≤ available d n := measureReal_nonneg
  have hc := (availableBounds hd n).2
  by_cases hn : n*(excludedCoeff*d^3) ≤ 1/2
  · cases n with
    | zero => simpa using hc
    | succ k =>
      have hv := availableDouble hd (k+1) hn
      rw [Nat.add_sub_cancel] at hv
      have hu : k*(excludedCoeff*d^3) ≤ 1/2 := by
        have hh := hb.1.trans hb.2
        push_cast at hn
        linarith
      have hw : available d (k-1) ≤ 4*available d (k+1) := by
        linarith [availableDouble hd k hu]
      have hh : 0 ≤ pairPenalty d := by unfold pairPenalty; positivity
      have ht := mul_le_mul_of_nonneg_left hw (show 0 ≤ (k+1:ℝ)*k*pairPenalty d by positivity)
      have hl := mul_le_mul_of_nonneg_left (availableBounds hd k).2
        (mul_nonneg (show 0 ≤ (k+1:ℝ) by positivity) hb.1)
      have hg := (rejectionRate hd k).1
      push_cast
      linarith [mul_nonneg (show 0 ≤ (k+1:ℝ)*pairPenalty d by positivity) hp]
  have hl : n*overlapMass d ≤ 4*n^2*pairPenalty d := by
    unfold pairPenalty
    have hs := mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg (α := ℝ) n)
    nlinarith [sq_nonneg (n*(excludedCoeff*d^3)-1/2)]
  exact hc.trans (le_mul_of_one_le_right hp (by linarith))

noncomputable def logAvailableBound (d : ℝ) (n : ℕ) :=
  -((n:ℝ)*(n-1)/2)*overlapMass d+4*(n:ℝ)^3*pairPenalty d

theorem availableExp {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    available d n ≤ exp (logAvailableBound d n) := by
  induction n with
  | zero => simp [logAvailableBound,availableZero]
  | succ k ih =>
    have hh : 0 ≤ pairPenalty d := by unfold pairPenalty; positivity
    have hl : 1 - k*overlapMass d + 4*k^2*pairPenalty d ≤
        exp (logAvailableBound d (k+1)-logAvailableBound d k) := by
      refine le_trans ?_ (add_one_le_exp _)
      unfold logAvailableBound
      push_cast
      linarith [mul_nonneg (show 0 ≤ (k:ℝ)^2 by positivity) hh,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh]
    refine (availableStep hd k).trans ((mul_le_mul_of_nonneg_left hl
      (show 0 ≤ available d k from measureReal_nonneg)).trans ?_)
    exact (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans_eq (by rw [← exp_add,add_sub_cancel])

theorem availableLog {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (hn : 0 < available d n) :
    log (available d n) ≤ logAvailableBound d n := by
  simpa using log_le_log hn (availableExp hd n)
end P23081
