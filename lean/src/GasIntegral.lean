import GasMeas
open MeasureTheory Real Set Filter
namespace P23081
variable {T A B t : ℝ} {g l : GasField}

structure GasControl (g : GasField) (T A : ℝ) : Prop where
  pos : 0 ≤ A
  meas : GasMeas g
  bound : GasBound g T A

variable (hg : GasControl g T A) (hl : GasControl l T B) (hT : T ≤ 1/16)
  (ht : t ∈ Icc 0 T) (x v : R3)
include hg hl hT ht

theorem gasAngleInt (w : R3) : Integrable (gasTerm (g t x) (l t x) v w) angles := by
  refine (integrable_const (μ := angles) (A*B*speed v*envelopeY t x v*gasPartner w)).mono' ?_ ?_
  · exact (termJoint hg.meas hl.meas (measurable_const (a := t)) (measurable_const (a := x))
      (measurable_const (a := v)) (measurable_const (a := w)) measurable_id).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_eq_abs]
  exact gasTermBound hg.pos hl.pos hg.bound hl.bound hT ht x v w a

theorem partnerInt : Integrable (fun w => ∫ a, gasTerm (g t x) (l t x) v w a ∂angles) := by
  let R := A*B*speed v*envelopeY t x v
  refine (gasPartnerInt.const_mul (angles.real univ * R)).mono' ?_ ?_
  · exact (angularJoint hg.meas hl.meas (measurable_const (a := t)) (measurable_const (a := x))
      (measurable_const (a := v)) measurable_id).aestronglyMeasurable
  filter_upwards with w
  have h := norm_integral_le_of_norm_le (integrable_const (μ := angles) (R * gasPartner w))
    (f := gasTerm (g t x) (l t x) v w) (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs]; exact gasTermBound hg.pos hl.pos hg.bound hl.bound hT ht x v w a)
  rw [integral_const,smul_eq_mul,← mul_assoc] at h
  exact h

theorem alongInt : IntegrableOn (fun s => gasQ (g s (back t s x v)) (l s (back t s x v)) v)
    (Ioc 0 t) := by
  let C := gasConstant*A*B*envelopeY t x v
  have hi := ((dampingInt t (cloudY t x v)).const_mul (speed v)).const_mul C
  refine hi.mono' ?_ ?_
  · have hx : Measurable (fun s => back t s x v) := by unfold back; fun_prop
    exact (gasQJoint hg.meas hl.meas measurable_id hx (measurable_const (a := v))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  have hu := gasQBound hg.pos hl.pos hg.bound hl.bound hT ⟨hs.1.le,hs.2.trans ht.2⟩ (back t s x v) v
  rw [travelDecay] at hu
  exact hu.trans_eq (by unfold C; ring)
end P23081
