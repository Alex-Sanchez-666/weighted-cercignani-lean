import HardInformation
open MeasureTheory Set Filter Real
namespace P23081
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure X} {f : X → Y} {g : Y → X}

theorem transportLikelihood (hf : Measurable f) (hg : Measurable g)
    (hp : ∀ᵐ x ∂P, g (f x) = x) {w : X → ENNReal} (hw : Measurable w)
    (he : Q = P.withDensity w) : Q.map f = (P.map f).withDensity (w ∘ g) := by
  ext s hs
  rw [he,Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    setLIntegral_map hs (hw.comp hg) hf]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hp] with x hx
  simp only [Function.comp_apply,hx]

theorem reversibleKL [IsFiniteMeasure P] (hf : Measurable f) (hg : Measurable g)
    (hp : ∀ᵐ x ∂P, g (f x) = x) (hq : ∀ᵐ x ∂Q, g (f x) = x)
    {w : X → ENNReal} (hw : Measurable w) (he : Q = P.withDensity w) :
    (∫ y, logRN (Q.map f) (P.map f) y ∂Q.map f) = ∫ x, logRN Q P x ∂Q := by
  have h := transportLikelihood hf hg hp hw he
  have ha : Q ≪ P := by rw [he]; exact withDensity_absolutelyContinuous _ _
  have hb : Q.map f ≪ P.map f := by rw [h]; exact withDensity_absolutelyContinuous _ _
  have h₁ : Q.rnDeriv P =ᵐ[Q] w := by
    apply ha.ae_eq
    rw [he]; exact Measure.rnDeriv_withDensity P hw
  have h₂ : (Q.map f).rnDeriv (P.map f) =ᵐ[Q.map f] w ∘ g := by
    apply hb.ae_eq
    rw [h]; exact Measure.rnDeriv_withDensity _ (hw.comp hg)
  calc
    _ = ∫ y, log (w (g y)).toReal ∂Q.map f := by
      apply integral_congr_ae
      filter_upwards [h₂] with y hy
      simp only [logRN,hy,Function.comp_apply]
    _ = _ := by
      rw [integral_map (f := fun y => log (w (g y)).toReal) hf.aemeasurable (hw.comp hg).ennreal_toReal.log.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [hq,h₁] with x hx hr
      simp only [logRN,hx,hr]
end P23081
