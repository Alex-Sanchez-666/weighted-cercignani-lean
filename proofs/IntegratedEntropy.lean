import SourceBound
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}

theorem CloudWindow.qMeas (hw : CloudWindow h T e A B f) :
    Measurable (fun p : ℝ × GasState => qSection f p.1 p.2) :=
  gasQJoint hw.mild.control.meas hw.mild.control.meas measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

theorem CloudWindow.sourceMeas (hw : CloudWindow h T e A B f) :
    Measurable (fun p : ℝ × GasState => entropySource f p.1 p.2) := by
  have hm : Measurable (fun p : ℝ × GasState => gasSection f p.1 p.2) := hw.mild.control.meas
  exact (measurable_const.add hm.log).mul hw.qMeas

theorem CloudWindow.hInt (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    Integrable (kineticH f t) :=
  hw.crossInt ht (hw.mild.sectionMeas t) (Eventually.of_forall fun _ => hw.mild.nonneg t ht _ _)
    (hw.weightInt ht)

theorem CloudWindow.integratedMass (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    (∫ z, gasSection f t z) - (∫ z, gasSection f 0 z) = ∫ s in Ioc 0 t, ∫ z, qSection f s z :=
  pathIntegral (hw.sectionInt ht) (hw.sectionInt (left_mem_Icc.mpr hw.time.pos.le))
    (S := qSection f) hw.qMeas ((gasMajorIntegral t).1.const_mul pathRate)
    (fun _ hs => hw.qPath ⟨hs.1.le,hs.2.trans ht.2⟩ t) (hw.pathMass ht)

theorem CloudWindow.integratedEntropy (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    crossLog (gasSection f t) (gasSection f t) - crossLog (gasSection f 0) (gasSection f 0) =
      ∫ s in Ioc 0 t, ∫ z, entropySource f s z :=
  pathIntegral (hw.hInt ht) (hw.hInt (left_mem_Icc.mpr hw.time.pos.le))
    (S := entropySource f) hw.sourceMeas ((gasMajorIntegral t).1.const_mul entropyRate)
    (fun _ hs => hw.entropyPathBound ⟨hs.1.le,hs.2.trans ht.2⟩ t) (fun z => (hw.pathEntropy ht z).2)

private theorem atTime (g : ℝ → GasState → ℝ)
    (hg : Measurable (fun p : ℝ × GasState => g p.1 p.2)) (r : ℝ) :
    Measurable (g r) := hg.comp (f := fun z : GasState => (r,z)) (measurable_const.prodMk measurable_id)

theorem CloudWindow.qInt (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    Integrable (qSection f t) := by
  have hm := atTime (qSection f) hw.qMeas t
  refine ((gasMajorIntegral t).1.const_mul pathRate).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  simpa only [show travel t t z = z by simp [travel,back]] using hw.qPath ht t z

theorem CloudWindow.sourceInt (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    Integrable (entropySource f t) := by
  have hm := atTime (entropySource f) hw.sourceMeas t
  refine ((gasMajorIntegral t).1.const_mul entropyRate).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  simpa only [show travel t t z = z by simp [travel,back]] using hw.entropyPathBound ht t z
end P23081
