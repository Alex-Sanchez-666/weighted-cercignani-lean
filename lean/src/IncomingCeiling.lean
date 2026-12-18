import IncomingTree
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t U : ℝ} {f : GasField}

theorem CloudWindow.incomingCeiling (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hU : U ≤ treeWindow) (he : IncomingBalance f d U)
    (ht : t ∈ Icc 0 U) (s : ℕ) :
    ∀ᵐ x : GasTuple s, physicalSeries f d t x ≤ treeRadius^s := by
  have hb := (hw.incomingTree hp hd hU he).uniform (zero_le_one.trans treeRadiusOne)
    (le_add_of_nonneg_left zero_le_one) (treeWindowSmall hU)
    (by unfold envelopeFactor; positivity : 0 ≤ envelopeFactor d (3/2))
    (hw.incomingBound hd (fluxDomain d) U)
  filter_upwards [fluxDomainAE hd ht.1 s,incomingSeriesAE hd ht.1 f s] with x hx hu
  rw [← hu]
  exact (le_abs_self _).trans ((hb s t ht x hx).trans
    (by rw [one_mul]; exact capCeiling (ht.2.trans hU) x))

theorem CloudWindow.incomingFirst (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hU : U ≤ treeWindow) (he : IncomingBalance f d U)
    (ht : t ∈ Icc 0 U) :
    ∀ᵐ z, firstSeries f d t z ≤ treeRadius := by
  have hb := hw.incomingCeiling hp hd hU he ht 1
  simp only [pow_one] at hb
  exact (volume_preserving_funUnique (Fin 1) GasState).symm.quasiMeasurePreserving.ae hb
end P23081
