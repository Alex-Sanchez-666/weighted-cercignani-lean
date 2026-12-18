import ReadingsLimit
open MeasureTheory Real Set Filter
namespace P23081

theorem capSplit {u : R3} (hu : u ≠ 0) {F : R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ y, F y ∂surface) = ∫⁻ y in forwardCap u, F y + F (-y) ∂surface := by
  let G := (forwardCap u).indicator F
  let H := (forwardCap u).indicator (fun y => F (-y))
  have hg : Measurable G := hm.indicator (forwardMeas u)
  have hh : Measurable H := (hm.comp measurable_neg).indicator (forwardMeas u)
  have he : F =ᵐ[surface] fun y => G y + H (-y) := by
    filter_upwards [equatorNull hu] with y hy
    rcases lt_or_gt_of_ne hy with h|h
    · simp [G,H,forwardCap,inner_neg_right,not_le.mpr h,h.le]
    · simp [G,H,forwardCap,inner_neg_right,not_le.mpr h,h.le]
  rw [lintegral_congr_ae he,lintegral_add_left hg,surfaceNeg hh,lintegral_add_left hm,
    ← lintegral_indicator (forwardMeas u),← lintegral_indicator (forwardMeas u)]

noncomputable def deflection (u y : R3) := arccos (inner ℝ u y / ‖u‖)
noncomputable def polarAngle (u w : R3) := arccos (inner ℝ u w / ‖u‖^2)

theorem angleScale {u : R3} (hu : u ≠ 0) (y : R3) :
    polarAngle u (‖u‖ • y) = deflection u y := by
  rw [polarAngle,deflection,real_inner_smul_right]
  congr 1
  have := norm_ne_zero_iff.mpr hu
  field_simp

theorem angleOutgoing {u : R3} (hu : u ≠ 0) {a : ℝ} (ha : a ∈ Ioc 0 (π/2)) (b : ℝ) :
    polarAngle u (outgoing u a b) = a := by
  rw [polarAngle,out_dot,mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]
  exact arccos_cos ha.1.le (by linarith [ha.1,ha.2])

theorem angleRange : ∀ᵐ a ∂angles, a.1 ∈ Ioc (0:ℝ) (π/2) := by
  unfold angles
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

theorem angularUnfold {u : R3} (hu : u ≠ 0) {F : ℝ → R3 → ENNReal}
    (hm : Measurable (Function.uncurry F)) :
    (∫⁻ y, F (deflection u y) (‖u‖ • y) ∂surface) =
    ∫⁻ a, ENNReal.ofReal (sin a.1) *
      (F a.1 (outgoing u a.1 a.2) + F (π-a.1) (-(outgoing u a.1 a.2))) ∂angles := by
  have ha : Measurable (deflection u) := measurable_arccos.comp (by fun_prop)
  have hb : Measurable (polarAngle u) := measurable_arccos.comp (by fun_prop)
  let G := fun w => F (polarAngle u w) w + F (π-polarAngle u w) (-w)
  have hg : Measurable G := (hm.comp (hb.prodMk measurable_id)).add
    (hm.comp ((measurable_const.sub hb).prodMk measurable_neg))
  have hf : Measurable (fun y => F (deflection u y) (‖u‖ • y)) :=
    hm.comp (ha.prodMk (measurable_const.smul measurable_id))
  rw [capSplit hu hf]
  calc
    _ = ∫⁻ y in forwardCap u, G (‖u‖ • y) ∂surface := by
      apply lintegral_congr
      intro y
      simp only [G,angleScale hu,deflection,inner_neg_right,neg_div,arccos_neg,smul_neg]
    _ = _ := by
      rw [← foldedAngle hu hg]
      apply lintegral_congr_ae
      filter_upwards [angleRange] with a ha
      simp only [G,angleOutgoing hu ha]
end P23081
