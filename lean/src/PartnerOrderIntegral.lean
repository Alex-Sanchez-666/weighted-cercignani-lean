import PartnerIntegral
open MeasureTheory Real Set
namespace P23081
variable {k : ℕ}

noncomputable def toIntercept (r : ℝ) (y : GasTuple k) : GasTuple k :=
  fun j => travel r 0 (y j)

theorem toInterceptVolume (r : ℝ) (k : ℕ) :
    MeasurePreserving (toIntercept r (k := k)) volume volume :=
  measurePreserving_pi (fun _ : Fin k => volume) (fun _ => volume)
    (f := fun _ => travel r 0) (fun _ => travelPreserving r 0)

theorem partnerOrderIntegral {F : GasTuple k × R3 × ℝ × R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ y : GasTuple k, ∫⁻ w : R3, ∫⁻ r in Ioi (0:ℝ), ∫⁻ n, F (y,w,r,n) ∂surface) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ w : R3, ∫⁻ n, ∫⁻ y : GasTuple k, F (toIntercept r y,w,r,n) ∂volume ∂surface := by
  let μ := (volume : Measure R3).prod ((volume.restrict (Ioi (0:ℝ))).prod surface)
  have hh := lintegral_prod_symm (μ := volume) (ν := μ) F hm.aemeasurable
  rw [lintegral_prod F hm.aemeasurable] at hh
  let G := fun p : R3 × ℝ × R3 => ∫⁻ y, F (y,p)
  have hg : Measurable G := hm.lintegral_prod_left'
  have he : (∫⁻ p, G p ∂μ) =
      ∫⁻ w : R3, ∫⁻ r in Ioi (0:ℝ), ∫⁻ n, G (w,r,n) ∂surface := by
    rw [lintegral_prod G hg.aemeasurable]
    apply lintegral_congr
    intro w
    exact lintegral_prod _ (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable
  refine Eq.trans ?_ (hh.trans (he.trans ?_))
  · apply lintegral_congr
    intro y
    have hf : Measurable (fun p => F (y,p)) := hm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hf.aemeasurable]
    apply lintegral_congr
    intro w
    exact (lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
  have hi : Measurable (fun p : R3 × ℝ => ∫⁻ n, G (p.1,p.2,n) ∂surface) :=
    Measurable.lintegral_prod_right' (show Measurable
      (fun p : (R3 × ℝ) × R3 => G (p.1.1,p.1.2,p.2)) by fun_prop)
  rw [lintegral_lintegral_swap (f := fun w r => ∫⁻ n, G (w,r,n) ∂surface) hi.aemeasurable]
  apply lintegral_congr
  intro r
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro n
  exact ((toInterceptVolume r k).lintegral_comp
    (show Measurable (fun y => F (y,w,r,n)) by fun_prop)).symm
end P23081
