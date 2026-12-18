import PathEntropy
open MeasureTheory Real Set Filter
namespace P23081

theorem travelMeas (t s : ℝ) : Measurable (travel t s) := by
  unfold travel back
  fun_prop

theorem travelPreserving (t s : ℝ) : MeasurePreserving (travel t s) volume volume := by
  refine ⟨travelMeas _ _,?_⟩
  ext E hE
  let u := E.indicator (fun _ => (1:ENNReal))
  have hu : Measurable u := measurable_const.indicator hE
  have he : (∫⁻ z, u (travel t s z) ∂(volume : Measure R3).prod volume) =
      ∫⁻ z, u z ∂(volume : Measure R3).prod volume := by
    rw [lintegral_prod_symm (fun z => u (travel t s z)) (hu.comp (travelMeas t s)).aemeasurable,
      lintegral_prod_symm u hu.aemeasurable]
    apply lintegral_congr
    intro v
    exact lintegral_sub_right_eq_self (fun x => u (x,v)) ((t-s) • v)
  have hh : (∫⁻ z, u z ∂(volume.map (travel t s))) = ∫⁻ z, u z := by
    rw [lintegral_map hu (travelMeas t s)]
    exact he
  simpa only [u,lintegral_indicator hE,lintegral_const,Measure.restrict_apply_univ,one_mul] using hh

theorem travelIntegral (t s : ℝ) {u : GasState → ℝ} (hu : Measurable u) :
    (∫ z, u (travel t s z)) = ∫ z, u z := by
  rw [← integral_map (travelMeas t s).aemeasurable hu.aestronglyMeasurable,
    (travelPreserving t s).map_eq]

theorem pathIntegral {t : ℝ} {u v : GasState → ℝ} {S : ℝ → GasState → ℝ}
    (hu : Integrable u) (hv : Integrable v)
    (hs : Measurable (fun p : ℝ × GasState => S p.1 p.2))
    {M : GasState → ℝ} (hi : Integrable M)
    (hb : ∀ s ∈ Ioc 0 t, ∀ z, |S s (travel t s z)| ≤ M z)
    (he : ∀ z, u z - v (travel t 0 z) = ∫ s in Ioc 0 t, S s (travel t s z)) :
    (∫ z, u z) - (∫ z, v z) = ∫ s in Ioc 0 t, ∫ z, S s z := by
  let μ := volume.restrict (Ioc 0 t)
  have hm : Measurable (fun p : ℝ × GasState => S p.1 (travel t p.1 p.2)) := by
    apply hs.comp (f := fun p : ℝ × GasState => (p.1,travel t p.1 p.2))
    unfold travel back
    fun_prop
  have hj : Integrable (fun p : ℝ × GasState => S p.1 (travel t p.1 p.2)) (μ.prod volume) := by
    refine (hi.comp_snd μ).mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
    rw [Real.norm_eq_abs]
    exact hb _ hp _
  have hk := (travelPreserving t 0).integrable_comp hv.aestronglyMeasurable
  have hh : (∫ z, v (travel t 0 z)) = ∫ z, v z := by
    rw [← integral_map (travelMeas t 0).aemeasurable
      (show AEStronglyMeasurable v (volume.map (travel t 0)) by rw [(travelPreserving t 0).map_eq]; exact hv.1),
      (travelPreserving t 0).map_eq]
  rw [← hh,← integral_sub hu (show Integrable (fun z => v (travel t 0 z)) volume from hk.mpr hv)]
  simp_rw [he]
  rw [← integral_integral_swap (f := fun s z => S s (travel t s z)) hj]
  apply integral_congr_ae
  filter_upwards with s
  exact travelIntegral t s (hs.comp (measurable_const.prodMk measurable_id))
end P23081
