import GasLinear
open MeasureTheory Real Set Filter
namespace P23081
structure GasScore (h a : R3 → ℝ) : Prop where
  meas : Measurable a
  bound : ∀ v, |a v| ≤ 3*speed v
  moment : (∫ v, M v*h v*a v) = 1

variable {T e A t : ℝ} {h a : R3 → ℝ} {f : GasField}

theorem GasScore.transported (hp : GasProfile h) (hs : GasScore h a) (t e : ℝ) :
    Integrable (fun z : GasState => a z.2 * (freeCloud t z.1 z.2 * (e*h z.2))) ∧
    (∫ z : GasState, a z.2 * (freeCloud t z.1 z.2 * (e*h z.2))) = e := by
  have hi : Integrable (fun v => M v*h v*a v) := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hs.moment)
  have hm : Measurable M := by unfold M gaussian; fun_prop
  have hu := shearProduct (maxwellInt.mul_const e) hi (hm.mul_const e)
    ((hm.mul hp.smooth.continuous.measurable).mul hs.meas) t
  have he : (fun z : GasState => a z.2 * (freeCloud t z.1 z.2 * (e*h z.2))) =
      fun z : GasState => (M (z.1-t • z.2)*e)*(M z.2*h z.2*a z.2) := by
    funext z
    unfold freeCloud
    ring
  rw [he]
  exact ⟨hu.1,hu.2.trans (by rw [integral_mul_const,maxwellMass,hs.moment]; ring)⟩

theorem GasMild.sectionMeas (hf : GasMild h e T f) (t : ℝ) :
    Measurable (fun z : GasState => f t z.1 z.2) :=
  hf.control.meas.eval measurable_const measurable_fst measurable_snd

theorem freeSectionMeas (t : ℝ) : Measurable (fun z : GasState => freeCloud t z.1 z.2) :=
  (freeControl (T := 0)).meas.eval measurable_const measurable_fst measurable_snd

noncomputable def signalRate (A : ℝ) := 6*lossCoeff*A*majorMass

theorem GasMild.signalError (hf : GasMild h e T f) (hp : GasProfile h)
    (hT : GasTime T) (he : 0 < e) (ha : 0 ≤ A) (hd : GasBound (f-freeCloud) T (A*e))
    (ht : t ∈ Icc 0 T) (hs : GasScore h a) :
    Integrable (fun z : GasState => a z.2*(f t z.1 z.2-freeCloud t z.1 z.2)) ∧
    |signal (f t) t a - e| ≤ signalRate A*t*e := by
  let u := fun z : GasState => a z.2*(f t z.1 z.2-freeCloud t z.1 z.2)
  let b := fun z : GasState => a z.2*(freeCloud t z.1 z.2*(e*h z.2))
  have hm : Measurable (fun z : GasState => a z.2) := hs.meas.comp measurable_snd
  have hu : Measurable u := hm.mul ((hf.sectionMeas t).sub (freeSectionMeas t))
  have hb : Measurable b := hm.mul ((freeSectionMeas t).mul
    (measurable_const.mul (hp.smooth.continuous.measurable.comp measurable_snd)))
  have hx (z : GasState) : |u z-b z| ≤ 6*lossCoeff*A*t*e*gasMajor t z := by
    unfold u b
    rw [← mul_sub,abs_mul]
    refine (mul_le_mul (hs.bound z.2) (hf.linearError hT he ha hd ht z.1 z.2)
      (abs_nonneg _) (mul_pos (by norm_num) (speed_pos _)).le).trans_eq ?_
    unfold gasMajor
    ring
  have hi := majorEstimate (hu.sub hb) hx
  have hj := hs.transported hp t e
  have hk : Integrable u := by
    simpa only [b,Pi.add_def,sub_add_cancel] using hi.1.add hj.1
  refine ⟨hk,?_⟩
  have hn := hi.2
  change |∫ z, u z-b z| ≤ _ at hn
  rw [integral_sub hk hj.1,show (∫ z, b z) = e from hj.2] at hn
  exact hn.trans_eq (by unfold signalRate; ring)
end P23081
