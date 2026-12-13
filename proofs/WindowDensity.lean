import WindowMeasure
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

noncomputable def windowDensity (k R : ℝ) (w : ℝ → ℝ) (z : Phase) :=
  M z.1.1*M z.1.2*windowRate k R w ‖relVel z.1‖ z.2.1

theorem TailWindow.densityMeas (h : TailWindow K k H R D w) :
    Measurable (windowDensity k R w) := by
  have hm : Measurable (fun z : Phase => (‖relVel z.1‖,z.2.1)) := by unfold relVel; fun_prop
  exact Measurable.mul (by unfold M gaussian; fun_prop) ((windowRateMeas h.meas k R).comp hm)

theorem TailWindow.density (h : TailWindow K k H R D w) :
    windowMeasure K k R w = base.withDensity (fun z => ENNReal.ofReal (windowDensity k R w z)) := by
  ext S hs
  rw [windowMeasure,withDensity_apply _ hs,collisionMeasure,withDensity_apply _ hs,
    restrict_withDensity hs, lintegral_withDensity_eq_lintegral_mul _ (weight_meas K).ennreal_ofReal
       (show Measurable (fun z => windowFactor K k R w (pairMap z)) from (windowFactorMeas h.meas K k R).comp pairMapMeas)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae velocityNe,ae_restrict_of_ae ae_angle] with z hn ht
  simp only [Pi.mul_apply,windowFactor,collisionAngleMap hn ht]
  rw [← ENNReal.ofReal_mul (weight_nonneg K z)]
  have he := (h.ratio (norm_nonneg (relVel z.1)) z.2.1).2
  unfold windowDensity
  rw [← he]
  simp only [weight,pairMap,relVel]
  ring

theorem TailWindow.angleMass (h : TailWindow K k H R D w) (hr : R ≤ r) :
    (∫⁻ a, ENNReal.ofReal (windowRate k R w r a.1) ∂angles) = ENNReal.ofReal (r^k) := by
  have hh := (h.width r hr).1
  have hp := zero_lt_one.trans_le (h.radius.trans hr)
  have he : (fun a : ℝ × ℝ => ENNReal.ofReal (windowRate k R w r a.1)) =
      (Prod.fst ⁻¹' Ioc (w r) (2*w r) : Set (ℝ × ℝ)).indicator
        (fun _ => ENNReal.ofReal (r^k/(w r*(2*π)))) := by
    funext a
    by_cases ha : a.1 ∈ Ioc (w r) (2*w r) <;> simp [windowRate,hr,ha,Set.indicator]
  have hi : Ioc (w r) (2*w r) ⊆ Ioc 0 (π/2) :=
    Ioc_subset_Ioc hh.le (by linarith [(h.width r hr).2,sin_pi_div_two,sin_le (by positivity : (0:ℝ) ≤ π/2)])
  rw [he,lintegral_indicator (measurable_fst measurableSet_Ioc),lintegral_const,
    Measure.restrict_apply_univ,angles,show (Prod.fst ⁻¹' Ioc (w r) (2*w r) : Set (ℝ × ℝ)) =
      Ioc (w r) (2*w r) ×ˢ univ by ext; simp,Measure.prod_prod,Measure.restrict_apply_univ,
    Measure.restrict_apply measurableSet_Ioc,inter_eq_self_of_subset_left hi,
    Real.volume_Ioc,Real.volume_Ioc,sub_zero,show 2*w r-w r = w r by ring,
    ← ENNReal.ofReal_mul hh.le,← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ (by positivity)]
end P23081
