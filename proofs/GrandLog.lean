import GrandError
open MeasureTheory Real Set Filter
namespace P23081

theorem acceptGrand {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    (accept a d).toReal = exp (-a)*grand d 0 a := by
  have he : accept a d = ENNReal.ofReal (exp (-a)*grand d 0 a) := by
    have hn (n : ℕ) : 0 ≤ exp (-a)*grandTerm d 0 n a :=
      mul_nonneg (exp_pos _).le (mul_nonneg (by positivity) measureReal_nonneg)
    rw [accept,grand,← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg hn
      ((grandSum d 0 a).mul_left _)]
    apply tsum_congr
    intro n
    rw [freeCenters,Measure.smul_apply,smul_eq_mul,poissonWeight,grandTerm,Nat.add_zero,
      ← mul_assoc,ENNReal.ofReal_mul (show 0 ≤ exp (-a)*(a^n/(n.factorial:ℝ)) by positivity),available,Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [he,ENNReal.toReal_ofReal (mul_pos (exp_pos _) (grandPos d ha)).le]

noncomputable def clusterRest (d a : ℝ) := a-log (grand d 0 a) - a^2/2*overlapMass d
noncomputable def clusterSlope (d a : ℝ) := 1-grand d 1 a / grand d 0 a - a*overlapMass d

theorem clusterDeriv (d : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (clusterRest d) (clusterSlope d a) a := by
  have hu := (grandHasDeriv d a).log (grandPos d ha).ne'
  have hv := (((hasDerivAt_id' a).pow 2).div_const 2).mul_const (overlapMass d)
  have hh := ((hasDerivAt_id' a).sub hu).sub hv
  convert hh using 1
  unfold clusterSlope
  norm_num

theorem clusterSlopeBound {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    |clusterSlope d a| ≤ a^2*pairPenalty d := by
  have hp := grandPos d ha
  have hu := grandBounds hd ha
  have he : clusterSlope d a * grand d 0 a =
      grand d 0 a-grand d 1 a - (a*overlapMass d)*grand d 0 a := by
    rw [clusterSlope,sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
  have hn : 0 ≤ a^2*pairPenalty d*grand d 0 a := by unfold pairPenalty; positivity
  apply le_of_mul_le_mul_right _ hp
  rw [show |clusterSlope d a| *grand d 0 a = |clusterSlope d a*grand d 0 a| by rw [abs_mul,abs_of_pos hp]]
  rw [he,abs_le]
  constructor <;> linarith [hu.1,hu.2]

theorem clusterEstimate {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    |-log (accept a d).toReal - a^2/2*overlapMass d| ≤ a^3*pairPenalty d := by
  have hc : ContinuousOn (clusterRest d) (Icc 0 a) :=
    fun x hx => (clusterDeriv d hx.1).continuousAt.continuousWithinAt
  obtain ⟨b,hb,hv⟩ := exists_hasDerivAt_eq_slope (clusterRest d) (clusterSlope d) ha hc
    (fun x hx => clusterDeriv d hx.1.le)
  have hz : clusterRest d 0 = 0 := by simp [clusterRest,grandAtZero]
  rw [hz,sub_zero,sub_zero] at hv
  have he : -log (accept a d).toReal - a^2/2*overlapMass d = clusterSlope d b*a := by
    rw [acceptGrand ha.le,log_mul (exp_pos _).ne' (grandPos d ha.le).ne',log_exp,
      hv,div_mul_cancel₀ _ ha.ne',clusterRest]
    ring
  rw [he,abs_mul,abs_of_pos ha]
  have hs := (clusterSlopeBound hb.1.le hd).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hb.1.le hb.2.le 2) (by unfold pairPenalty; positivity))
  exact (mul_le_mul_of_nonneg_right hs ha.le).trans_eq (by ring)
end P23081
