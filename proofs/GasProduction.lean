import HardSection
open MeasureTheory Real Set Filter
namespace P23081
theorem integrateBetween {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ}
    (hm : Measurable u) (hi : Integrable v μ) (hb : ∀ᵐ x ∂μ, u x ∈ Icc 0 (v x)) :
    Integrable u μ ∧ (∫ x, u x ∂μ) ∈ Icc 0 (∫ x, v x ∂μ) := by
  have hu : Integrable u μ := hi.mono' hm.aestronglyMeasurable (hb.mono fun x hx => by
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2)
  exact ⟨hu,integral_nonneg_of_ae (hb.mono fun _ hx => hx.1),
    integral_mono_ae hu hi (hb.mono fun _ hx => hx.2)⟩

noncomputable def hardTerm (f : GasField) (t : ℝ) (x : R3) (z : Phase) :=
  ‖z.1.1-z.1.2‖ * (sin z.2.1/2) * gasDiss f t x z
noncomputable def gasProduction (f : GasField) (t : ℝ) := ∫ x, D hardSection (f t x)
noncomputable def gasBudget (f : GasField) (T : ℝ) := ∫ t in Ioc 0 T, gasProduction f t

theorem hardFormula (f : GasField) (t : ℝ) (x : R3) :
    D hardSection (f t x) = ∫ z, hardTerm f t x z ∂base := by
  simp only [D,hardFold,show hardSection.γ = 1 from rfl,Real.rpow_one,hardTerm,gasDiss]

variable {T e A B t : ℝ} {h : R3 → ℝ} {f : GasField}
theorem hardMeas {X : Type*} [MeasurableSpace X] (hf : GasMeas f)
    {s : X → ℝ} {x : X → R3} {z : X → Phase} (hs : Measurable s) (hx : Measurable x)
    (hz : Measurable z) : Measurable (fun y => hardTerm f (s y) (x y) (z y)) := by
  have hj := jump_meas.comp hz
  have hv := hz.fst.fst
  have hw := hz.fst.snd
  have ha := (hf.eval hs hx hv).mul (hf.eval hs hx hw)
  have hb := (hf.eval hs hx (hv.add hj)).mul (hf.eval hs hx (hw.sub hj))
  exact (((hv.sub hw).norm.mul (hz.snd.fst.sin.div_const _))).mul
    (((hb.sub ha).mul (hb.div ha).log).div_const _)

instance gasBaseSFinite : SFinite base := by unfold base; infer_instance

theorem hardDMeas {X : Type*} [MeasurableSpace X] (hf : GasMeas f)
    {s : X → ℝ} {x : X → R3} (hs : Measurable s) (hx : Measurable x) :
    Measurable (fun y => D hardSection (f (s y) (x y))) := by
  simp_rw [hardFormula]
  apply paramIntegral
  exact hardMeas hf (hs.comp measurable_fst) (hx.comp measurable_fst) measurable_snd

theorem productionMeas (hf : GasMeas f) : Measurable (gasProduction f) := by
  unfold gasProduction
  apply paramIntegral
  exact hardDMeas hf measurable_fst measurable_snd

theorem CloudWindow.hardBound (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (x : R3) :
    ∀ᵐ z ∂base, hardTerm f t x z ∈ Icc 0 (dissRate A*e^2*broad x*broadPair z) := by
  filter_upwards [ae_angle] with z hz
  have hs := sin_nonneg_of_nonneg_of_le_pi hz.1.le (by linarith [hz.2,pi_pos])
  have hd := hw.dissUpper ht x z
  have hk : ‖z.1.1-z.1.2‖ * (sin z.2.1/2) ≤ speed z.1.1*speed z.1.2 :=
    (mul_le_of_le_one_right (norm_nonneg _) (by linarith [sin_le_one z.2.1])).trans (gasSpeedBound _ _)
  have hr : 0 ≤ dissRate A*e^2 := by unfold dissRate; positivity
  have hy := splitPairY ⟨ht.1,ht.2.trans hw.time.small⟩ x z.1.1 z.1.2
  have hu := hd.2.trans (mul_le_mul_of_nonneg_left hy hr)
  unfold hardTerm
  refine ⟨mul_nonneg (by positivity) hd.1, (mul_le_mul hk hu hd.1
    (mul_pos (speed_pos _) (speed_pos _)).le).trans_eq ?_⟩
  unfold broadPair broadSpeed
  ring
end P23081
