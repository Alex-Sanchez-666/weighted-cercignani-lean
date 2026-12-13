import RateIntegral
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s k : ℕ} {d t r : ℝ} {x : GasTuple s} {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    {w n : R3} {i : Fin s} {j : Fin (k+1)} {b : Bool}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem DeepTrack.sectorLaw (hs : DeepTrack d t x X L) (hd : 0 < d)
    (ht : 0 < t) (hu : t ≤ treeWindow) (hw : CloudWindow h T e A B f) :
    SectorLaw f d t x X := by
  intro k
  have hh := hs.balance hd ht hw k
  rw [hs.segments.fullFlux,hs.segments.fullFlux] at hh
  have hp := hw.totalPair hd hu hs.segments.balance k
  have he := congrArg ENNReal.toReal hh
  have hn : (k+1 : ENNReal) ≠ ⊤ := by finiteness
  have hk : (k+1 : ENNReal).toReal = (k+1:ℝ) := by
    rw [ENNReal.toReal_add (by finiteness) (by simp)]
    simp
  rw [ENNReal.toReal_add (hw.sliceFinite hd _ _ _) (ENNReal.mul_ne_top hn (hp.finite false)),
      ENNReal.toReal_add (hw.sliceFinite hd _ _ _) (ENNReal.mul_ne_top hn (hp.finite true)),
      ENNReal.toReal_mul,ENNReal.toReal_mul,hk] at he
  change (sliceMass (incomingWeight f d t) (k+1) x).toReal -
    (sliceMass (incomingWeight f d 0) (k+1) (X 0)).toReal = _
  linear_combination he + (k+1:ℝ)*hp.signed
end P23081
