import PathMoment
open MeasureTheory Real Set Filter
namespace P23081

structure DensityClose (u q : GasState → ℝ) (η : ℝ) : Prop where
  meas : Measurable q
  nonneg : ∀ z, 0 ≤ q z
  errorInt : Integrable (fun z => |q z-u z|)
  error : (∫ z, |q z-u z|) ≤ η

variable {h : R3 → ℝ} {T e A B t d θ : ℝ} {f : GasField}
    {F : Cloud → Cloud} {q : GasState → ℝ}

theorem CloudWindow.pathReadout (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hθ : θ ∈ Ioc 0 1)
    (hf : Measurable F) (hs : ∀ᵐ z ∂initialEnsemble h e d, ParticlePath d 0 z t (F z))
    (h1 : FirstIntensity d ((initialEnsemble h e d).map F) q)
    (hc : DensityClose (gasSection f t) q (d^θ)) :
    ReadoutApproximation f t (d^θ) q := by
  haveI := hw.prepared hp
  have hi : Integrable q := by
    apply (hc.errorInt.add (hw.sectionInt ht)).mono' hc.meas.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (hc.nonneg z)]
    change q z ≤ |q z-gasSection f t z|+gasSection f t z
    linarith [le_abs_self (q z-gasSection f t z)]
  have he : (∫ z, count z ∂(initialEnsemble h e d).map F) = meanN (d^2)⁻¹ d := by
    have hm : Measurable count := cloudMeas fun n => by
      change Measurable (fun _ : Sector n => (n:ℝ)); exact measurable_const
    rw [integral_map hf.aemeasurable hm.aestronglyMeasurable]
    refine (integral_congr_ae ?_).trans (initialMean (preparation (perturb h e)) hd.1)
    exact hs.mono fun z hz => congrArg Nat.cast hz.countEq
  have hv : 0 < ∫ z, q z := by
    rw [← h1.total hi,he]
    linarith [(scaledMean hd.1).1,initialSmall hd]
  have ha := hw.initialReadout hp hd hθ
  have hj : Integrable (fun z => firstProfile f d z*gasWeight 0 z) := by
    simp_rw [mul_comm _ (gasWeight 0 _)]
    exact ha.momentInt
  obtain ⟨h₀,e₀⟩ := hw.initialIntensity hp hd.1 (initialSmall hd) _ (weightMeas 0) hj
  obtain ⟨h₂,e₂⟩ := pathMoment hd.1.le hf hs h₀
  have hk := h1.weightedInt hd.1 hc.meas hc.nonneg hi hv h₂
  refine ⟨hc.meas,Eventually.of_forall hc.nonneg,hk,?_,hc.errorInt,hc.error⟩
  have hq : Integrable (fun z => q z*gasWeight t z) := by
    simp_rw [mul_comm _ (gasWeight t _)]
    exact hk
  have hu := (h1 _ (weightMeas t) hq).2
  simp_rw [mul_comm _ (gasWeight 0 _)] at e₀
  simp_rw [mul_comm _ (gasWeight t _)] at hu
  rw [hw.weightConservation ht,← hu]
  exact (mul_le_mul_of_nonneg_left e₂ (sq_nonneg d)).trans (e₀.trans_le ha.moment)
end P23081
