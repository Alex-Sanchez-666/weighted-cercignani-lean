import RejectionRate
import Mathlib.Analysis.Calculus.SmoothSeries
open MeasureTheory Real Set Metric Filter
namespace P23081

noncomputable def grandTerm (d : ℝ) (k n : ℕ) (a : ℝ) :=
  a^n/(n.factorial:ℝ)*available d (n+k)
noncomputable def grand (d : ℝ) (k : ℕ) (a : ℝ) := ∑' n, grandTerm d k n a
noncomputable def grandDeriv (d : ℝ) (n : ℕ) (a : ℝ) :=
  if n = 0 then 0 else grandTerm d 1 (n-1) a

theorem availableZero (d : ℝ) : available d 0 = 1 := by
  have he : allowed d 0 = univ := by
    ext x
    exact iff_of_true (fun i => Fin.elim0 i) (mem_univ _)
  rw [available,he,measureReal_univ_eq_one]

theorem grandTermBound (d : ℝ) (k n : ℕ) (a : ℝ) :
    ‖grandTerm d k n a‖ ≤ |a|^n/(n.factorial:ℝ) := by
  have hu : |available d (n+k)| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ available d (n+k) from measureReal_nonneg)]
    exact measureReal_le_one
  rw [grandTerm,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ))]
  exact mul_le_of_le_one_right (by positivity) hu

theorem grandSum (d : ℝ) (k : ℕ) (a : ℝ) : Summable (fun n => grandTerm d k n a) :=
  (Real.summable_pow_div_factorial |a|).of_norm_bounded fun n => grandTermBound d k n a

theorem grandAtZero (d : ℝ) : grand d 0 0 = 1 := by
  rw [grand,tsum_eq_single 0]
  · simp [grandTerm,availableZero]
  intro n hn
  simp [grandTerm,zero_pow hn]

theorem grandPos (d : ℝ) {a : ℝ} (ha : 0 ≤ a) : 0 < grand d 0 a := by
  have hn (n : ℕ) : 0 ≤ grandTerm d 0 n a := mul_nonneg (by positivity) measureReal_nonneg
  exact lt_of_lt_of_le (by simp [grandTerm,availableZero] : 0 < grandTerm d 0 0 a)
    ((grandSum d 0 a).le_tsum 0 (fun n _ => hn n))

theorem grandTermDeriv (d : ℝ) (n : ℕ) (a : ℝ) :
    HasDerivAt (grandTerm d 0 n) (grandDeriv d n a) a := by
  cases n with
  | zero =>
    unfold grandTerm
    simpa [grandTerm,grandDeriv,availableZero] using (hasDerivAt_const a (1:ℝ))
  | succ n =>
    have hu := (((hasDerivAt_id' a).pow (n+1)).div_const ((n+1).factorial:ℝ)).mul_const
      (available d (n+1))
    convert hu using 1
    simp [grandDeriv,grandTerm,Nat.factorial_succ]
    field_simp
    simp

theorem grandHasDeriv (d a : ℝ) : HasDerivAt (grand d 0) (grand d 1 a) a := by
  let R := |a|+1
  let u := fun n : ℕ => R^(n-1)/((n-1).factorial:ℝ)
  have hs : Summable u := (summable_nat_add_iff 1).mp (by
    simpa [u] using Real.summable_pow_div_factorial R)
  have hx : a ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-R) R) : ‖grandDeriv d n y‖ ≤ u n := by
    unfold grandDeriv
    split
    · rw [norm_zero]; unfold u R; positivity
    exact (grandTermBound d 1 _ y).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le _) (by positivity))
  have he := hasDerivAt_tsum_of_isPreconnected hs isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => grandTermDeriv d n y) hb hx (grandSum d 0 a) hx
  have hu : Summable (fun n => grandDeriv d n a) := hs.of_norm_bounded fun n => hb n a hx
  rw [hu.tsum_eq_zero_add] at he
  simpa [grandDeriv,grand] using he
end P23081
