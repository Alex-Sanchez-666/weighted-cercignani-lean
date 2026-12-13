import VirialSource
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}
theorem CloudWindow.virialInt (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    Integrable (virialSource f t) := by
  have hm : Measurable (fun z : GasState => virialSource f t z) :=
    hw.virialMeas.comp (f := fun z : GasState => (t,z)) (measurable_const.prodMk measurable_id)
  refine ((gasMajorIntegral t).1.const_mul (16*exp (1/16)*pathRate)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  simpa only [show travel t t z = z by simp [travel,back]] using hw.weightPathBound ht t z

theorem CloudWindow.weightConservation (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    (∫ z, gasWeight t z*gasSection f t z) = ∫ z, gasWeight 0 z*gasSection f 0 z := by
  rw [← sub_eq_zero]
  have he (z) : gasWeight t z*gasSection f t z -
      gasWeight 0 (travel t 0 z)*gasSection f 0 (travel t 0 z) =
      ∫ s in Ioc 0 t, virialSource f s (travel t s z) := by
    simp_rw [virialSource,weightTravel]
    rw [integral_const_mul,← hw.pathMass ht z,mul_sub]
  rw [pathIntegral (hw.weightInt ht) (hw.weightInt (left_mem_Icc.mpr hw.time.pos.le))
    (S := virialSource f) hw.virialMeas ((gasMajorIntegral t).1.const_mul (16*exp (1/16)*pathRate))
    (fun _ hs => hw.weightPathBound ⟨hs.1.le,hs.2.trans ht.2⟩ t) he]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hh
  have hu : s ∈ Icc 0 T := ⟨hh.1.le,hh.2.trans ht.2⟩
  have hi : Integrable (virialSource f s) ((volume : Measure R3).prod volume) := hw.virialInt hu
  change (∫ z, virialSource f s z ∂(volume : Measure R3).prod volume) = 0
  rw [integral_prod _ hi]
  simp_rw [hw.localWeight hu,integral_zero]
end P23081
