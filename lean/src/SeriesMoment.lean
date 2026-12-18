import EnvelopeSum
import MovingSampler
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d L η : ℝ} {f : GasField} {q : GasState → ℝ}

theorem CloudWindow.firstCeiling (hw : CloudWindow h T e A B f)
    (hd : 0 < d) (ht : 0 ≤ t) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᵐ z, firstSeries f d t z ≤ L := by
  have hb (v) : perturb h e v ≤ 3/2 := by
    unfold perturb
    linarith [(abs_le.mp (hw.small v)).2]
  let E := MeasurableEquiv.funUnique (Fin 1) GasState
  have he : MeasurePreserving E.symm := (volume_preserving_funUnique (Fin 1) GasState).symm
  refine ⟨max 1 (envelopeFactor d (3/2) * (3/2 * cloudConst)),le_max_left _ _,?_⟩
  filter_upwards [he.quasiMeasurePreserving.ae (hw.seriesGaussian hd ht (by norm_num) hb 1)]
    with z hz
  refine hz.trans (le_trans ?_ (le_max_right _ _))
  rw [tupleDensity,Fin.prod_univ_one,pow_one,gasSection,cloudFormula]
  apply mul_le_mul_of_nonneg_left _ (by unfold envelopeFactor; positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_of_le_one_right cloudConstPos.le (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (cloudYNonneg _ _ _)) (by norm_num)))

theorem CloudWindow.seriesMoment (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) :
    let q := firstSeries f d t
    0 < (∫ x, q x) ∧ ReadoutApproximation f t (∫ x, |q x-gasSection f t x|) q := by
  let q := firstSeries f d t
  haveI := hw.prepared hp
  have h1 := hw.seriesFirst hp hd.1 ht.1
  have hf := evolveAt d t
  let F := fun z => evolve d z t
  have hs := (hw.evolved hp hd.1).mono (fun _ hz => hz t ht.1)
  obtain ⟨hm,hi⟩ := hw.firstSeriesInt hp hd.1 ht.1
  have hc : DensityClose (gasSection f t) q (∫ x, |q x-gasSection f t x|) :=
    ⟨hm,fun _ => ENNReal.toReal_nonneg,(hi.sub' (hw.sectionInt ht)).abs,le_rfl⟩
  have he : (∫ z, count z ∂(initialEnsemble h e d).map F) = meanN (d^2)⁻¹ d := by
    have hm : Measurable count := cloudMeas fun n => by
      change Measurable (fun _ : Sector n => (n:ℝ)); exact measurable_const
    rw [integral_map hf.aemeasurable hm.aestronglyMeasurable]
    refine (integral_congr_ae ?_).trans (initialMean (preparation (perturb h e)) hd.1)
    exact hs.mono fun z hz => congrArg Nat.cast hz.countEq
  have hv : 0 < ∫ z, q z := by
    rw [← h1.total hi,he]
    linarith [(scaledMean hd.1).1,initialSmall hd]
  have ha := hw.initialReadout hp hd (show (1:ℝ) ∈ Ioc 0 1 by simp)
  have hj : Integrable (fun z => firstProfile f d z*gasWeight 0 z) := by
    simp_rw [mul_comm _ (gasWeight 0 _)]
    exact ha.momentInt
  obtain ⟨h₀,e₀⟩ := hw.initialIntensity hp hd.1 (initialSmall hd) _ (weightMeas 0) hj
  obtain ⟨h₂,e₂⟩ := pathMoment hd.1.le hf hs h₀
  have hk := h1.weightedInt hd.1 hc.meas hc.nonneg hi hv h₂
  refine ⟨hv,hc.meas,Eventually.of_forall hc.nonneg,hk,?_,hc.errorInt,hc.error⟩
  have hq : Integrable (fun z => q z*gasWeight t z) := by
    simp_rw [mul_comm _ (gasWeight t _)]
    exact hk
  have hu := (h1 _ (weightMeas t) hq).2
  simp_rw [mul_comm _ (gasWeight 0 _)] at e₀
  simp_rw [mul_comm _ (gasWeight t _)] at hu
  rw [hw.weightConservation ht,← hu]
  exact (mul_le_mul_of_nonneg_left e₂ (sq_nonneg d)).trans (e₀.trans_le ha.moment)
end P23081
