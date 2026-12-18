import CollisionIdentity
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}

theorem CloudWindow.massConservation (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hs : CollisionSymmetry) (ht : t ∈ Icc 0 T) : (∫ z, gasSection f t z) = 1 := by
  rw [← sub_eq_zero,← hw.initialMass hp,hw.integratedMass ht]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hh
  have hu : s ∈ Icc 0 T := ⟨hh.1.le,hh.2.trans ht.2⟩
  have hi : Integrable (qSection f s) ((volume : Measure R3).prod volume) := hw.qInt hu
  change (∫ z, qSection f s z ∂(volume : Measure R3).prod volume) = 0
  rw [integral_prod _ hi]
  simp_rw [hw.localMass hs hu,integral_zero]

theorem CloudWindow.entropyBalance (hw : CloudWindow h T e A B f) (hs : CollisionSymmetry)
    (ht : t ∈ Icc 0 T) :
    crossLog (gasSection f 0) (gasSection f 0) -
      crossLog (gasSection f t) (gasSection f t) = gasBudget f t := by
  rw [← neg_sub,hw.integratedEntropy ht,gasBudget,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hh
  have hu : s ∈ Icc 0 T := ⟨hh.1.le,hh.2.trans ht.2⟩
  have hi : Integrable (entropySource f s) ((volume : Measure R3).prod volume) := hw.sourceInt hu
  change -(∫ z, entropySource f s z ∂(volume : Measure R3).prod volume) = gasProduction f s
  rw [integral_prod _ hi]
  simp_rw [hw.localEntropy hs hu,integral_neg,neg_neg]
  rfl
end P23081
