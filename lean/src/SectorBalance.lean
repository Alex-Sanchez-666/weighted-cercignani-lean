import AnchoredTrack
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t U : ℝ} {f : GasField} {s : ℕ}

def SectorLaw (f : GasField) (d t : ℝ) (x : GasTuple s) (y : ℝ → GasTuple s) : Prop :=
  ∀ k : ℕ, rawTerm f d (k+1) s t x - rawTerm f d (k+1) s 0 (y 0) =
      ((k+1:ℝ)*d^2) * fluxAlong d t y (rawTerm f d k)

theorem CloudWindow.sumSectorBalance (hw : CloudWindow h T e A B f)
    (hd : 0 < d) (ht : t ≤ treeWindow) {x : GasTuple s} {y : ℝ → GasTuple s}
    (hy : BalanceTrack d t x y)
    (hz : incomingWeight f d t (packSector s x) = incomingWeight f d 0 (packSector s (y 0)))
    (he : SectorLaw f d t x y) :
    incomingSeries f d s t x = incomingSeries f d s 0 (y 0) +
      fluxAlong d t y (incomingSeries f d) := by
  have hv : fluxTerm f d 0 s t x = fluxTerm f d 0 s 0 (y 0) := by
    simp only [fluxTerm,sliceZeroEq,hz]
  have hh := (hw.fluxTermSum hd t x).sub (hw.fluxTermSum hd 0 (y 0))
  have ha := (hasSum_nat_add_iff' 1).mpr hh
  simp only [Finset.sum_range_one,hv,sub_self,sub_zero] at ha
  simp_rw [fun k => sectorRecurrence f hd k x y (he k)] at ha
  exact sub_eq_iff_eq_add'.mp (ha.unique (hw.sectorTimePair hd ht hy).signed)
end P23081
