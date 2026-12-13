import SurfaceInvariance
open MeasureTheory Real Set Filter
namespace P23081

theorem capIntegral {F G : R3 → ENNReal} (hm : Measurable G)
    (he : ∀ a ∈ Ioc (0:ℝ) π, ∀ b, G (sphereDir a b) =
      if a ≤ π/2 then F (sphereDir a b) else 0) :
    (∫⁻ u, G u ∂surface) = ∫⁻ a in Ioc 0 (π/2), ∫⁻ b in Ioc 0 (2*π),
      ENNReal.ofReal (sin a)*F (sphereDir a b) := by
  rw [surfaceFormula hm]
  have hs : Ioc (0:ℝ) (π/2) ⊆ Ioc 0 π := Ioc_subset_Ioc_right (by linarith [pi_pos])
  have hr : volume.restrict (Ioc (0:ℝ) (π/2)) =
      (volume.restrict (Ioc (0:ℝ) π)).restrict (Ioc (0:ℝ) (π/2)) := by
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_self_of_subset_left hs]
  rw [hr,← lintegral_indicator (s := Ioc (0:ℝ) (π/2)) measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  simp_rw [he a ha]
  by_cases h : a ≤ π/2
  · rw [indicator_of_mem (show a ∈ Ioc (0:ℝ) (π/2) from ⟨ha.1,h⟩)]
    simp [h]
  rw [indicator_of_notMem (show a ∉ Ioc (0:ℝ) (π/2) from fun hh => h hh.2)]
  simp [h]

theorem frameDot (u : R3) (a b : ℝ) :
    inner ℝ u (reflectIso (‖u‖ • sphereDir 0 0 - u) (sphereDir a b)) = ‖u‖*cos a := by
  have hh := refl_dot (‖u‖ • sphereDir 0 0 - u) (‖u‖ • sphereDir 0 0) (sphereDir a b)
  rw [refl_send _ _ (by rw [norm_smul,sphereUnit,mul_one,Real.norm_of_nonneg (norm_nonneg _)]),
    real_inner_smul_left,sphere_dot] at hh
  exact hh

def forwardCap (u : R3) := {y : R3 | 0 ≤ inner ℝ u y}

theorem forwardMeas (u : R3) : MeasurableSet (forwardCap u) :=
  (isClosed_le continuous_const (show Continuous (fun y : R3 => inner ℝ u y) by fun_prop)).measurableSet

theorem foldedAngle {u : R3} (hu : u ≠ 0) {F : R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ a, ENNReal.ofReal (sin a.1) * F (outgoing u a.1 a.2) ∂angles) =
    ∫⁻ y in forwardCap u, F (‖u‖ • y) ∂surface := by
  let L := reflectIso (‖u‖ • sphereDir 0 0 - u)
  let G := (forwardCap u).indicator (fun y => F (‖u‖ • y))
  have hg : Measurable G := Measurable.indicator (by fun_prop) (forwardMeas u)
  rw [← lintegral_indicator (forwardMeas u),← surfaceIso L hg]
  have he (a : ℝ) (ha : a ∈ Ioc (0:ℝ) π) (b : ℝ) :
      G (L (sphereDir a b)) = if a ≤ π/2 then F (L (‖u‖ • sphereDir a b)) else 0 := by
    have hx : L (sphereDir a b) ∈ forwardCap u ↔ a ≤ π/2 := by
      change 0 ≤ inner ℝ u (L (sphereDir a b)) ↔ _
      unfold L
      rw [frameDot]
      constructor
      · intro h
        by_contra! hh
        exact (mul_neg_of_pos_of_neg (norm_pos_iff.mpr hu)
          (cos_neg_of_pi_div_two_lt_of_lt hh (by linarith [ha.2,pi_pos]))).not_ge h
      exact fun h => mul_nonneg (norm_nonneg _) (cos_nonneg_of_mem_Icc ⟨by linarith [ha.1,pi_pos],h⟩)
    simp only [G,indicator,hx,map_smul]
  have ht := capIntegral (F := fun y => F (L (‖u‖ • y))) (G := fun y => G (L y))
    (hg.comp L.continuous.measurable) he
  refine Eq.trans ?_ ht.symm
  unfold angles
  have hc : Measurable (fun p : ℝ × ℝ => outgoing u p.1 p.2) :=
    L.continuous.measurable.comp (measurable_const.smul sphere_cont.measurable)
  rw [lintegral_prod _ (measurable_fst.sin.ennreal_ofReal.mul
    (show Measurable (fun a : ℝ × ℝ => F (outgoing u a.1 a.2)) from hm.comp hc)).aemeasurable]
  rfl
end P23081
