import ContactSeries
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t U : ℝ} {f : GasField} {D : TreeDomain}

theorem CloudWindow.treeCeiling (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (hT : U ≤ treeWindow)
    (he : TreeExpansion D (contactSeries f d) d treeRadius treeSlope U)
    (ht : t ∈ Icc 0 U) (s : ℕ) (ha : ∀ᵐ x, x ∈ D s t) :
    ∀ᵐ x : GasTuple s, physicalSeries f d t x ≤ treeRadius^s := by
  have hb := he.uniform (zero_le_one.trans treeRadiusOne)
    (le_add_of_nonneg_left zero_le_one) (treeWindowSmall hT)
    (by unfold envelopeFactor; positivity : 0 ≤ envelopeFactor d (3/2)) (hw.contactBound hd D U)
  filter_upwards [ha,contactSeriesAE hd ht.1 f s] with x hx hu
  rw [← hu]
  exact (le_abs_self _).trans ((hb s t ht x hx).trans
    (by rw [one_mul]; exact capCeiling (ht.2.trans hT) x))

theorem CloudWindow.treeFirstCeiling (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (hT : U ≤ treeWindow)
    (he : TreeExpansion D (contactSeries f d) d treeRadius treeSlope U)
    (ht : t ∈ Icc 0 U) (ha : ∀ᵐ x, x ∈ D 1 t) :
    ∀ᵐ z, firstSeries f d t z ≤ treeRadius := by
  have hb := hw.treeCeiling hd hT he ht 1 ha
  simp only [pow_one] at hb
  exact (volume_preserving_funUnique (Fin 1) GasState).symm.quasiMeasurePreserving.ae hb
end P23081
