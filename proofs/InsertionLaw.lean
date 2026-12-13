import MarkedParticle
open MeasureTheory Real Set Filter
namespace P23081

private theorem shiftZero (g : ℕ → ENNReal) (h : g 0 = 0) : (∑' n, g n) = ∑' n, g (n+1) := by
  rw [tsum_eq_zero_add' ENNReal.summable,h,zero_add]

set_option maxHeartbeats 300000
theorem insertionSeries {a : ℝ} (ha : 0 < a) (d : ℝ) (Q : Measure R3) [IsProbabilityMeasure Q]
    {u : GasState → ENNReal} (hu : Measurable u) :
    (∫⁻ z, markedSum u z ∂ensemble (hardCenters a d) Q) =
      ∑' n, ENNReal.ofReal a * ∫⁻ y, sliceWeight a d n y*(∫⁻ v, u (y,v) ∂Q) ∂maxwellLaw := by
  have hz : (∫⁻ z, markedSum u z ∂((hardCenters a d 0).prod (sample Q 0)).map (Sigma.mk 0)) = 0 := by
    rw [lintegral_map (markedMeas hu) (sectorMeas 0)]
    simp [markedSum]
  rw [ensemble,lintegral_sum_measure,shiftZero (fun n => ∫⁻ z, markedSum u z ∂((hardCenters a d n).prod (sample Q n)).map (Sigma.mk n)) hz]
  exact tsum_congr (markedSector Q ha hu d)

theorem insertionLaw {a : ℝ} (ha : 0 < a) (d : ℝ) (Q : Measure R3) [IsProbabilityMeasure Q]
    {u : GasState → ENNReal} (hu : Measurable u) :
    (∫⁻ z, markedSum u z ∂ensemble (hardCenters a d) Q) =
      ENNReal.ofReal a * ∫⁻ y, ENNReal.ofReal (insertionChance a d y.1)*u y ∂maxwellLaw.prod Q := by
  have hg : Measurable (fun y => ∫⁻ v, u (y,v) ∂Q) := Measurable.lintegral_prod_right hu
  rw [insertionSeries ha d Q hu]
  rw [ENNReal.tsum_mul_left,← lintegral_tsum (μ := maxwellLaw) (f := fun n y => sliceWeight a d n y*
    (∫⁻ v, u (y,v) ∂Q)) (fun n => ((sliceWeightMeas a d n).mul hg).aemeasurable)]
  have hm : Measurable (fun y : GasState => ENNReal.ofReal (insertionChance a d y.1)*u y) :=
    ((insertionMeas ha d).comp measurable_fst).ennreal_ofReal.mul hu
  rw [lintegral_prod _ hm.aemeasurable]
  apply congrArg (fun x : ENNReal => ENNReal.ofReal a * x)
  apply lintegral_congr
  intro y
  rw [ENNReal.tsum_mul_right,sliceWeightSum ha,← lintegral_const_mul _
    (show Measurable (fun v => u (y,v)) from hu.comp (measurable_const.prodMk measurable_id))]

noncomputable def firstProfile (f : GasField) (d : ℝ) (z : GasState) :=
  gasSection f 0 z * insertionChance (d^2)⁻¹ d z.1

variable {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField}

theorem CloudWindow.firstMeas (hw : CloudWindow h T e A B f) (hd : 0 < d) :
    Measurable (firstProfile f d) :=
  (hw.mild.sectionMeas 0).mul ((insertionMeas (show 0 < (d^2)⁻¹ by positivity) d).comp measurable_fst)

theorem CloudWindow.firstMarked (hw : CloudWindow h T e A B f) (hp : GasProfile h) (hd : 0 < d)
    {u : GasState → ENNReal} (hu : Measurable u) :
    (∫⁻ z, markedSum u z ∂initialEnsemble h e d) =
      ENNReal.ofReal (d^2)⁻¹ * ∫⁻ y, ENNReal.ofReal (firstProfile f d y)*u y := by
  haveI := hw.prepared hp
  have ha : 0 < (d^2)⁻¹ := by positivity
  rw [initialEnsemble,insertionLaw ha d _ hu,← hw.initialLaw hp,profileLaw]
  have hm : Measurable (gasSection f 0) := hw.mild.sectionMeas 0
  have hh : Measurable (fun y : GasState => ENNReal.ofReal (insertionChance (d^2)⁻¹ d y.1)*u y) :=
    ((insertionMeas ha d).comp measurable_fst).ennreal_ofReal.mul hu
  rw [lintegral_withDensity_eq_lintegral_mul volume hm.ennreal_ofReal
    hh]
  congr 1
  apply lintegral_congr
  intro y
  have hn : 0 ≤ gasSection f 0 y := hw.mild.nonneg 0 (left_mem_Icc.mpr hw.time.pos.le) _ _
  rw [firstProfile,ENNReal.ofReal_mul hn,mul_assoc]
  rfl
end P23081
