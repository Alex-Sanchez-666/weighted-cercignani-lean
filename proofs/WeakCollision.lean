import IntegratedEntropy
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def weakTerm (g φ : R3 → ℝ) (z : Phase) :=
  φ z.1.1 * gasTerm g g z.1.1 z.1.2 z.2

theorem weakMeas {g φ : R3 → ℝ} (hg : Measurable g) (hφ : Measurable φ) :
    Measurable (weakTerm g φ) := by
  have hv : Measurable (fun z : Phase => z.1.1) := by fun_prop
  have hw : Measurable (fun z : Phase => z.1.2) := by fun_prop
  have hh : Measurable (fun z : Phase => ‖z.1.1-z.1.2‖ * (sin z.2.1/2)) := by fun_prop
  exact (hφ.comp hv).mul (hh.mul (((hg.comp (hv.add jump_meas)).mul
    (hg.comp (hw.sub jump_meas))).sub ((hg.comp hv).mul (hg.comp hw))))

theorem weakIntegral {g φ : R3 → ℝ} (hi : Integrable (weakTerm g φ) base) :
    (∫ v, φ v * gasQ g g v) = ∫ z, weakTerm g φ z ∂base := by
  unfold base at hi ⊢
  rw [integral_prod _ hi,integral_prod _ hi.integral_prod_left]
  unfold weakTerm gasQ
  simp_rw [integral_const_mul]

variable {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}
theorem CloudWindow.weakBound (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (x : R3)
    {φ : R3 → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ v, |φ v| ≤ C*gasWeight t (x,v)) (z : Phase) :
    |weakTerm (f t x) φ z| ≤ (C*gasRadius*gasRadius*(16*exp (1/16))) *
      (broadSpeed z.1.1*gasPartner z.1.2) := by
  let v := z.1.1
  let w := z.1.2
  have ha := hw.mild.control
  have hi := gasTermBound ha.pos ha.pos ha.bound ha.bound hw.time.small ht x v w z.2
  have he : gasWeight t (x,v)*envelopeY t x v ≤ 16*exp (1/16)*broad v := by
    have hh := pathEnvelope (ht.2.trans hw.time.small) (t := t) (x,v)
    rw [show travel t t (x,v) = (x,v) by simp [travel,back],
      show back t t (x,v).1 (x,v).2 = x by simp [back]] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    simp only [cloudY]
    nlinarith [sq_nonneg ‖x-t • v‖,sq_nonneg ‖v‖]
  have hn : 0 ≤ gasPartner w := mul_nonneg (speed_pos _).le (exp_pos _).le
  have hl := gasRadiusPos
  have hv := speed_pos v
  have hh := mul_le_mul_of_nonneg_left he
    (show 0 ≤ C*gasRadius*gasRadius*speed v*gasPartner w by positivity)
  rw [weakTerm,abs_mul]
  refine (mul_le_mul (hb v) hi (abs_nonneg _) ((abs_nonneg _).trans (hb v))).trans ?_
  change _ ≤ _ * (broadSpeed v*gasPartner w)
  unfold broadSpeed
  exact le_trans (le_of_eq (by ring)) (hh.trans_eq (by ring))

theorem CloudWindow.weakInt (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (x : R3)
    {φ : R3 → ℝ} (hm : Measurable φ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ v, |φ v| ≤ C*gasWeight t (x,v)) : Integrable (weakTerm (f t x) φ) base := by
  have hu : Measurable (f t x) := (hw.mild.sectionMeas t).comp
    (f := fun v => (x,v)) (measurable_const.prodMk measurable_id)
  have hi := (broadSpeedInt.mul_prod gasPartnerInt).comp_fst angles
  exact (hi.const_mul _).mono' (weakMeas hu hm).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hw.weakBound ht x hc hb z)
end P23081
