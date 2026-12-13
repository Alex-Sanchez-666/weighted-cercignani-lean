import ParticlePath
open MeasureTheory Real Set Filter
namespace P23081
variable {P : Measure Cloud} {q : GasState → ℝ} {d t : ℝ} {F : Cloud → Cloud}

theorem FirstIntensity.weightedInt (h : FirstIntensity d P q) (hd : 0 < d)
    (hm : Measurable q) (hn : ∀ x, 0 ≤ q x) (hi : Integrable q) (hp : 0 < ∫ x, q x)
    (hj : Integrable (particleSum (gasWeight t)) P) :
    Integrable (fun x => gasWeight t x*q x) := by
  let m := ∫ x, q x
  haveI : IsProbabilityMeasure (profileLaw (normalizedOne q)) :=
    densityProbability (fun z => div_nonneg (hn z) hp.le) (hi.div_const _)
      (by unfold normalizedOne; rw [integral_div,div_self hp.ne'])
  have hu := (h.pooling hd hm hn hi hp).reflect (weightMeas t)
    (fun z => zero_le_one.trans (weightOne t z)) hj
  unfold profileLaw normalizedOne at hu
  rw [integrable_withDensity_iff_integrable_smul' (hm.div_const m).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hu
  refine (hu.mul_const m).congr (Eventually.of_forall fun z => ?_)
  change (ENNReal.ofReal (q z/m)).toReal * gasWeight t z * m = _
  rw [ENNReal.toReal_ofReal (div_nonneg (hn z) hp.le)]
  have hx : m ≠ 0 := hp.ne'
  field_simp
  unfold m; ring

theorem pathMoment (hd : 0 ≤ d) (hf : Measurable F)
    (hs : ∀ᵐ z ∂P, ParticlePath d 0 z t (F z))
    (hi : Integrable (particleSum (gasWeight 0)) P) :
    Integrable (particleSum (gasWeight t)) (P.map F) ∧
    (∫ z, particleSum (gasWeight t) z ∂P.map F) ≤ ∫ z, particleSum (gasWeight 0) z ∂P := by
  have hm := (particleSumMeas (weightMeas t)).aestronglyMeasurable (μ := P.map F)
  rw [integrable_map_measure hm hf.aemeasurable,integral_map hf.aemeasurable hm]
  have he : (particleSum (gasWeight t) ∘ F) ≤ᵐ[P] particleSum (gasWeight 0) :=
    hs.mono fun z h => h.virial hd
  have hj : Integrable (particleSum (gasWeight t) ∘ F) P := by
    refine hi.mono' ((particleSumMeas (weightMeas t)).comp hf).aestronglyMeasurable ?_
    filter_upwards [he] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg]
    · exact hz
    change 0 ≤ particleSum (gasWeight t) (F z)
    unfold particleSum
    exact Finset.sum_nonneg fun _ _ => zero_le_one.trans (weightOne _ _)
  exact ⟨hj,integral_mono_ae hj hi he⟩
end P23081
