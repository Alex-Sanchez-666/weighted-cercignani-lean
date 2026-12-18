import WeightedSigns
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

open InformationTheory
variable {P Q μ : Measure Cloud} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem factorKL {w : Snapshot → ENNReal} (hm : Measurable w)
    (he : P = Q.withDensity (w ∘ forgetLabels)) :
    klDiv (P.map forgetLabels) (Q.map forgetLabels) = klDiv P Q := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) forgetMeas.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := Q) forgetMeas.aemeasurable
  have hd : P.map forgetLabels = (Q.map forgetLabels).withDensity w := by
    ext s hs
    rw [he,Measure.map_apply forgetMeas hs,withDensity_apply _ (forgetMeas hs),
      withDensity_apply _ hs,setLIntegral_map hs hm forgetMeas]
    rfl
  have ha : P ≪ Q := he ▸ withDensity_absolutelyContinuous _ _
  have hb : P.map forgetLabels ≪ Q.map forgetLabels := by
    rw [hd]; exact withDensity_absolutelyContinuous _ _
  have hu : (P.map forgetLabels).rnDeriv (Q.map forgetLabels) =ᵐ[Q.map forgetLabels] w := by
    rw [hd]; exact Measure.rnDeriv_withDensity _ hm
  have hv : P.rnDeriv Q =ᵐ[Q] w ∘ forgetLabels := by
    rw [he]; exact Measure.rnDeriv_withDensity _ (hm.comp forgetMeas)
  have hx := ae_of_ae_map forgetMeas.aemeasurable hu
  rw [klDiv_eq_lintegral_klFun,klDiv_eq_lintegral_klFun,if_pos ha,if_pos hb,
    lintegral_map _ forgetMeas]
  · apply lintegral_congr_ae
    filter_upwards [hx,hv] with z hz hz'
    simp only [Function.comp_apply] at hz hz'
    rw [hz,hz']
  fun_prop
end P23081
