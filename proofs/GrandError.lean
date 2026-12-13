import GrandSeries
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def grandPrev (d a : ℝ) (n : ℕ) := if n = 0 then 0 else grandTerm d 0 (n-1) a
noncomputable def grandDiff (d a : ℝ) (n : ℕ) := grandTerm d 0 (n+1) a-grandTerm d 1 (n+1) a

theorem grandPrevSum (d a : ℝ) : HasSum (grandPrev d a) (grand d 0 a) := by
  have hs : Summable (grandPrev d a) := (summable_nat_add_iff 1).mp (by
    simpa [grandPrev] using grandSum d 0 a)
  have he := hs.tsum_eq_zero_add
  simp only [grandPrev,↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel,zero_add] at he
  exact hs.hasSum_iff.mpr he

theorem grandDiffSum (d a : ℝ) : HasSum (grandDiff d a) (grand d 0 a-grand d 1 a) := by
  have hh := (grandSum d 0 a).sub (grandSum d 1 a)
  have hz : grandTerm d 0 0 a-grandTerm d 1 0 a = 0 := by
    simpa [grandTerm] using rejectionZero d
  have he := hh.tsum_eq_zero_add
  rw [hz,zero_add,Summable.tsum_sub (grandSum d 0 a) (grandSum d 1 a)] at he
  have hs : Summable (grandDiff d a) := (summable_nat_add_iff 1).mpr hh
  exact hs.hasSum_iff.mpr he.symm

theorem penaltyShift (d a : ℝ) (n : ℕ) :
    (a^(n+1)/((n+1).factorial:ℝ))*((n+1:ℝ)*n*pairPenalty d*available d (n-1)) =
      (a^2*pairPenalty d)*grandPrev d a n := by
  cases n with
  | zero => simp [grandPrev]
  | succ k =>
    simp only [grandPrev,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,grandTerm,Nat.add_zero,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    field_simp

theorem grandDiffBounds {d a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (n : ℕ) :
    let L := (a*overlapMass d)*grandTerm d 0 n a
    let E := (a^2*pairPenalty d)*grandPrev d a n
    grandDiff d a n ∈ Icc (L-E) L := by
  let W := a^(n+1)/((n+1).factorial:ℝ)
  have hw : 0 ≤ W := by unfold W; positivity
  have he : grandDiff d a n = W*(available d (n+1)-available d (n+2)) := by
    simp [grandDiff,grandTerm,W,mul_sub]
  have hl : W*((n+1:ℝ)*overlapMass d*available d n) = (a*overlapMass d)*grandTerm d 0 n a := by
    simp only [grandTerm,W,Nat.add_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    field_simp
  have hh := rejectionRate hd n
  have hu := mul_le_mul_of_nonneg_left hh.1 hw
  have hv := mul_le_mul_of_nonneg_left hh.2 hw
  rw [mul_sub,hl,show W*_ = _ from penaltyShift d a n] at hu
  rw [hl] at hv
  rw [he]
  exact ⟨hu,hv⟩

theorem grandBounds {d a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) :
    (a*overlapMass d)*grand d 0 a - (a^2*pairPenalty d)*grand d 0 a ≤ grand d 0 a-grand d 1 a ∧
    grand d 0 a-grand d 1 a ≤ (a*overlapMass d)*grand d 0 a := by
  have hl := (grandSum d 0 a).hasSum.mul_left (a*overlapMass d)
  have he := (grandPrevSum d a).mul_left (a^2*pairPenalty d)
  have hu := grandDiffSum d a
  exact ⟨hasSum_le (fun n => (grandDiffBounds hd ha n).1) (hl.sub he) hu,
    hasSum_le (fun n => (grandDiffBounds hd ha n).2) hu hl⟩
end P23081
