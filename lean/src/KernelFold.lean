import SurfaceSplit
open MeasureTheory Real Set Filter
namespace P23081

theorem weightedAngular (K : Kernel) (u : R3) {H : R3 → ℝ} (hm : Measurable H)
    (he : ∀ w, H (-w) = H w) (hz : u = 0 → H 0 = 0) :
    (∫⁻ y, ENNReal.ofReal (K.b (deflection u y)*H (‖u‖ • y)) ∂surface) =
    ∫⁻ a, ENNReal.ofReal (folded K.b a.1*H (outgoing u a.1 a.2)) ∂angles := by
  by_cases hu : u = 0
  · have ho (a b : ℝ) : outgoing u a b = 0 := by
      apply norm_eq_zero.mp
      have hh := out_sq u a b
      rw [hu,norm_zero] at hh
      rw [hu]; nlinarith
    have h := hz hu
    simp only [ho,show ‖u‖ = 0 by simp [hu],zero_smul,h,mul_zero,ENNReal.ofReal_zero,lintegral_zero]
  have hh : Measurable (Function.uncurry fun t w => ENNReal.ofReal (K.b t*H w)) :=
    ((K.meas.comp measurable_fst).mul (hm.comp measurable_snd)).ennreal_ofReal
  rw [angularUnfold hu hh]
  apply lintegral_congr_ae
  filter_upwards [angleRange,angleSinNonneg] with a ha hs
  have hp := K.pos a.1 ⟨ha.1,by linarith [ha.1,ha.2]⟩
  have hq := K.pos (π-a.1) ⟨by linarith [ha.1,ha.2],by linarith [ha.1]⟩
  rw [he,ENNReal.ofReal_mul hp,ENNReal.ofReal_mul hq,← add_mul,← ENNReal.ofReal_add hp hq,
    ← mul_assoc,← ENNReal.ofReal_mul hs,mul_comm (sin _),ENNReal.ofReal_mul (folded_pos K ha)]
  rfl

abbrev SpherePhase := (R3 × R3) × R3
noncomputable def sphereBase : Measure SpherePhase := (volume.prod volume).prod surface

noncomputable def sphereKernel (K : Kernel) (H : SpherePhase → ℝ) (z : SpherePhase) :=
  let u := z.1.1-z.1.2
  K.b (deflection u z.2) * H (z.1,‖u‖ • z.2)

noncomputable def reducedKernel (K : Kernel) (H : SpherePhase → ℝ) (z : Phase) :=
  folded K.b z.2.1 * H (z.1,outgoing (z.1.1-z.1.2) z.2.1 z.2.2)

theorem sphereKernelMeas (K : Kernel) {H : SpherePhase → ℝ} (hm : Measurable H) :
    Measurable (sphereKernel K H) := by
  unfold sphereKernel deflection
  exact (K.meas.comp (measurable_arccos.comp (by fun_prop))).mul (hm.comp (by fun_prop))

theorem reducedKernelMeas (K : Kernel) {H : SpherePhase → ℝ} (hm : Measurable H) :
    Measurable (reducedKernel K H) := by
  have ho : Measurable (fun z : Phase => outgoing (z.1.1-z.1.2) z.2.1 z.2.2) := by
    have h := (measurable_const.smul jump_meas : Measurable (fun z => (2:ℝ) • jump z)).add
      ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))
    simpa only [jump,shift,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,sub_add_cancel,
      Function.comp_apply] using h
  have hb : Measurable (folded K.b) := (K.meas.add (K.meas.comp
    (measurable_const.sub measurable_id))).mul measurable_id.sin
  exact (hb.comp (measurable_fst.comp measurable_snd)).mul (hm.comp (measurable_fst.prodMk ho))
end P23081
