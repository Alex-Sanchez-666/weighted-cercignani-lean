import WindowDensity
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

noncomputable def windowPair (k R : ℝ) (p : R3 × R3) :=
  if R ≤ ‖relVel p‖ then M p.1*M p.2*‖relVel p‖^k else 0

theorem TailWindow.marginal (h : TailWindow K k H R D w)
    {F : R3 × R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ z, F z.1 ∂windowMeasure K k R w) =
      ∫⁻ p, ENNReal.ofReal (windowPair k R p)*F p ∂(volume : Measure R3).prod volume := by
  have hf : Measurable (fun z : Phase => F z.1) := hm.comp measurable_fst
  rw [h.density,lintegral_withDensity_eq_lintegral_mul _ h.densityMeas.ennreal_ofReal hf,
    base]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ (h.densityMeas.ennreal_ofReal.mul hf).aemeasurable]
  apply lintegral_congr
  intro p
  have h1 := Mpos p.1
  have h2 := Mpos p.2
  by_cases hp : R ≤ ‖relVel p‖
  · simp only [windowDensity,windowPair,if_pos hp,ENNReal.ofReal_mul (mul_pos h1 h2).le]
    have hm1 : Measurable (fun a : ℝ × ℝ => ENNReal.ofReal (windowDensity k R w (p,a))) := h.densityMeas.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)
    simp only [windowDensity,ENNReal.ofReal_mul (mul_pos h1 h2).le] at hm1
    rw [lintegral_mul_const _ hm1,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h.angleMass hp]
  simp [windowDensity,windowPair,windowRate,hp]

theorem TailWindow.regular (h : TailWindow K k H R D w) :
    ∀ᵐ z ∂windowMeasure K k R w, R ≤ ‖relVel z.1‖ ∧
      z.2.1 ∈ Ioc (w ‖relVel z.1‖) (2*w ‖relVel z.1‖) := by
  rw [h.density,ae_withDensity_iff h.densityMeas.ennreal_ofReal]
  filter_upwards with z hz
  by_contra he
  simp only [windowDensity,windowRate,if_neg he,mul_zero,ENNReal.ofReal_zero,ne_eq,not_true_eq_false] at hz
end P23081
