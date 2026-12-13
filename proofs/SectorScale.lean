import SectorTime
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d t : ℝ}

noncomputable def rawTerm (f : GasField) (d : ℝ) (k : ℕ) : TreeField :=
  fun _ t x => (sliceMass (incomingWeight f d t) k x).toReal

theorem fluxScaleTerm (f : GasField) (d : ℝ) (k s : ℕ) (t : ℝ) (x : GasTuple s) :
    fluxTerm f d k s t x = poissonProb (d^2)⁻¹ k * rawTerm f d k s t x :=
  ENNReal.toReal_mul

theorem fluxScaleAlong (f : GasField) (d t : ℝ) (k : ℕ) (y : ℝ → GasTuple s) :
    fluxAlong d t y (fluxTerm f d k) =
      poissonProb (d^2)⁻¹ k * fluxAlong d t y (rawTerm f d k) := by
  unfold fluxAlong signedBranch
  simp_rw [fluxScaleTerm,mul_left_comm (inner ℝ _ _) (poissonProb _ k),
    integral_const_mul,← Finset.mul_sum,integral_const_mul]

theorem fluxPoisson (hd : 0 < d) (k : ℕ) :
    poissonProb (d^2)⁻¹ (k+1) * ((k+1:ℝ)*d^2) = poissonProb (d^2)⁻¹ k := by
  have hh := congrArg ENNReal.toReal (poissonPick hd 1 k)
  simp only [ENNReal.toReal_mul,pow_one,ENNReal.toReal_ofReal (sq_nonneg d),
    Nat.descFactorial_succ,Nat.sub_zero,Nat.descFactorial_zero,mul_one,
    ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_one,ENNReal.toReal_add (by finiteness : (↑k : ENNReal) ≠ ⊤) (by simp : (1 : ENNReal) ≠ ⊤),ENNReal.toReal_one] at hh
  unfold poissonProb
  rw [← hh]
  ring

theorem sectorRecurrence (f : GasField) (hd : 0 < d) (k : ℕ)
    (x : GasTuple s) (y : ℝ → GasTuple s)
    (he : rawTerm f d (k+1) s t x - rawTerm f d (k+1) s 0 (y 0) =
      ((k+1:ℝ)*d^2) * fluxAlong d t y (rawTerm f d k)) :
    fluxTerm f d (k+1) s t x - fluxTerm f d (k+1) s 0 (y 0) =
      fluxAlong d t y (fluxTerm f d k) := by
  rw [fluxScaleTerm,fluxScaleTerm,← mul_sub,he,← mul_assoc,fluxPoisson hd,fluxScaleAlong]
end P23081
