import FiniteV3
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace P23081.V3

def steps (L r θ : ℝ) : ℕ := ⌈L / (r*θ)⌉₊
def pushed (L r θ : ℝ) := (steps L r θ : ℝ) * θ

theorem steps_geometry {L r θ : ℝ} (hL : 1 ≤ L) (hr : 4*L ≤ r)
    (hθ : θ ∈ Ioc 0 (π/2)) :
    1 ≤ steps L r θ ∧ pushed L r θ ∈ Icc (L/r) (π/2) ∧
    min 1 (r^2 * θ^2) * (steps L r θ : ℝ)^2 ≤ 4*L^2 := by
  have hp : 0 < L := by linarith
  have rp : 0 < r := by linarith
  have tp := hθ.1
  have z : 0 < r*θ := by positivity
  have hn : 0 < steps L r θ := Nat.ceil_pos.mpr (div_pos hp z)
  have lo := (div_le_iff₀ z).mp (Nat.le_ceil (L/(r*θ)))
  have up := Nat.ceil_lt_add_one (div_nonneg hp.le z.le)
  change (steps L r θ : ℝ) < _ at up
  change L ≤ (steps L r θ : ℝ) * _ at lo
  refine ⟨hn, ⟨(div_le_iff₀ rp).mpr (by unfold pushed; nlinarith),?_⟩,?_⟩
  · by_cases h : L ≤ r*θ
    · have hn1 : steps L r θ ≤ 1 := Nat.ceil_le.mpr (by simpa using (div_le_one z).mpr h)
      simpa [pushed, le_antisymm hn1 hn] using hθ.2
    have hu := (lt_div_iff₀ z).mp (show (steps L r θ : ℝ) - 1 < L/(r*θ) by linarith)
    have hh : pushed L r θ ≤ 1/2 := by
      apply le_of_mul_le_mul_right _ rp
      unfold pushed
      nlinarith
    have b : |sin (π/2)| ≤ |π/2| := Real.abs_sin_le_abs
    rw [Real.sin_pi_div_two,abs_one,abs_of_pos (by positivity : 0 < π/2)] at b
    linarith
  · by_cases h : L ≤ r*θ
    · have hn1 : steps L r θ ≤ 1 := Nat.ceil_le.mpr (by simpa using (div_le_one z).mpr h)
      rw [le_antisymm hn1 hn,Nat.cast_one,one_pow,mul_one]
      exact (min_le_left _ _).trans (by nlinarith)
    have hu := (lt_div_iff₀ z).mp (show (steps L r θ : ℝ) - 1 < L/(r*θ) by linarith)
    have hv : r*θ*(steps L r θ : ℝ) ≤ 2*L := by nlinarith
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    rw [← mul_pow,← mul_pow]
    nlinarith [pow_le_pow_left₀ (by positivity) hv 2]

theorem path_bound (f : ℕ → ℝ) (n : ℕ) :
    (f n - f 0)^2 ≤ n * ∑ i ∈ Finset.range n, (f (i+1)-f i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun _ => (1:ℝ)) (fun i => f (i+1)-f i)
  simp only [one_mul,Finset.sum_range_sub,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
  exact h

theorem angular_chain {L r θ : ℝ} (hL : 1 ≤ L) (hr : 4*L ≤ r)
    (hθ : θ ∈ Ioc 0 (π/2)) (f : ℕ → ℝ) :
    min 1 (r^2 * θ^2) * (f (steps L r θ) - f 0)^2 ≤
    4*L^2 * ((∑ i ∈ Finset.range (steps L r θ), (f (i+1)-f i)^2) / steps L r θ) := by
  obtain ⟨hn,_,h⟩ := steps_geometry hL hr hθ
  have hp : 0 < (steps L r θ : ℝ) := by exact_mod_cast (show 0 < steps L r θ from hn)
  apply le_trans (mul_le_mul_of_nonneg_left (path_bound f _) (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ hp]
  convert mul_le_mul_of_nonneg_right h (show 0 ≤ ∑ i ∈ Finset.range (steps L r θ), (f (i+1)-f i)^2 by positivity) using 1
  ring
end P23081.V3
