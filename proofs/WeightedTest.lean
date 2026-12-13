import LogEnvelope
open MeasureTheory Real Set Filter
namespace P23081

theorem weightedTruncation {w p u K m : ℝ} (hw : 0 ≤ w) (hp : 0 ≤ p) (hu : 0 ≤ u)
    (hk : 0 ≤ K) (hm : exp (w/16)*w*u ≤ m) :
    w*|p-u| ≤ w*p-w*u+2*K*|p-u|+2*exp (-K/16)*m := by
  have hm0 := (mul_nonneg (mul_nonneg (exp_pos _).le hw) hu).trans hm
  have hx : 0 ≤ 2*exp (-K/16)*m := by positivity
  have hy : 0 ≤ 2*K*|p-u| := by positivity
  rcases le_total u p with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hy ⊢
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hy ⊢
  rcases le_total w K with h1|h1
  · linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)]
  have hz : w*u ≤ exp (-K/16)*m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
    rw [← mul_assoc,← mul_assoc,← exp_add,mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hw hu) (one_le_exp_iff.mpr (by linarith))
  linarith [mul_nonneg hw hp]

structure ReadoutApproximation (f : GasField) (t η : ℝ) (p : GasState → ℝ) : Prop where
  meas : Measurable p
  nonneg : ∀ᵐ z, 0 ≤ p z
  momentInt : Integrable (fun z => gasWeight t z*p z)
  moment : (∫ z, gasWeight t z*p z) ≤ ∫ z, gasWeight t z*gasSection f t z
  errorInt : Integrable (fun z => |p z-gasSection f t z|)
  error : (∫ z, |p z-gasSection f t z|) ≤ η

variable {T e A B t η K : ℝ} {h : R3 → ℝ} {f : GasField} {p : GasState → ℝ}
theorem ReadoutApproximation.weighted (hp : ReadoutApproximation f t η p)
    (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (hk : 0 ≤ K) :
    (∫ z, gasWeight t z*|p z-gasSection f t z|) ≤
      2*K*η + 2*exp (-K/16)*(tailConst*majorMass) := by
  have hi := hw.weightInt ht
  have hj := (gasMajorIntegral t).1.const_mul tailConst
  have hf := hp.momentInt.sub hi
  have hg := hp.errorInt.const_mul (2*K)
  have hl := hj.const_mul (2*exp (-K/16))
  have hu := (hf.add hg).add hl
  refine (integral_mono_of_nonneg (Eventually.of_forall fun z =>
    mul_nonneg (zero_le_one.trans (weightOne t z)) (abs_nonneg (p z-gasSection f t z))) hu ?_).trans ?_
  · filter_upwards [hp.nonneg] with z hz
    exact weightedTruncation (zero_le_one.trans (weightOne t z)) hz
      (hw.mild.nonneg t ht z.1 z.2) hk (hw.tailPoint ht z)
  rw [integral_add' (hf.add hg) hl,integral_add' hf hg,integral_sub' hp.momentInt hi,
    integral_const_mul,integral_const_mul,integral_const_mul,(gasMajorIntegral t).2]
  linarith [hp.moment,mul_le_mul_of_nonneg_left hp.error (show 0 ≤ 2*K by positivity)]
end P23081
