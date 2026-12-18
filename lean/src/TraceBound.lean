import TurnTotal
import QuadraticIntegral
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open OrthogonalSpace
open scoped OrthogonalSpace
variable {F : Phase d → ℝ}

lemma arc_vel_cont (c : GreatCircle d) (Q : Iso d) (r : ℝ) :
    Continuous (fun x => arcVelocity r (turn Q⁻¹ (c.atAngle (x+π/2)))) := by
  have h : Continuous (fun x : ℝ => (turn Q⁻¹ (c.atAngle (x+π/2))).val) :=
    continuous_subtype_val.comp (act_cont.comp (continuous_const.prodMk
      (c.cont.comp (continuous_id.add continuous_const))))
  exact (h.prodMk h.neg).const_smul _


lemma smooth_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z w : ℝ → E} (hf : ContDiff ℝ 1 f) (hc : Continuous z)
    (hw : Continuous w) (he : ∀ x, HasDerivAt z (w x) x) {θ : ℝ} (ht : 0 < θ) :
    ENNReal.ofReal ((f (z θ)-f (z 0))^2) ≤ ENNReal.ofReal θ *
      ∫⁻ x in Ioc 0 θ, ENNReal.ofReal ((fderiv ℝ f (z x) (w x))^2) := by
  let g := fun x => fderiv ℝ f (z x) (w x)
  have hg : Continuous g := ((hf.continuous_fderiv le_rfl).comp hc).clm_apply hw
  have hi (x : ℝ) : HasDerivAt (f ∘ z) (g x) x :=
    ((hf.differentiable le_rfl) (z x)).hasFDerivAt.comp_hasDerivAt x (he x)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hi x) (hg.intervalIntegrable 0 θ)
  rw [intervalIntegral.integral_of_le ht.le,comp_apply,comp_apply] at h
  rw [← h]
  exact line_CS ht g


lemma step_tangent (F : Phase d → ℝ) (c : GreatCircle d) (Q : Iso d) (v : Vel d) (r x : ℝ) :
    ENNReal.ofReal ((fderiv ℝ F (traceCircle c Q v r x)
      (arcVelocity r (turn Q⁻¹ (c.atAngle (x+π/2)))))^2) ≤
      fieldCost (classicalField F) (traceCircle c Q v r x) :=
  bound_tangent F (p:=state v r (turn Q⁻¹ (c.atAngle x)))
    (rel_state v r (turn Q⁻¹ (c.atAngle x))) (turn_orth c Q x)

lemma trace_bound (c : GreatCircle d) (Q : Iso d) (v : Vel d) (r : ℝ)
    (hf : ContDiff ℝ 1 F) {θ : ℝ} (ht : 0 < θ) :
    inc (F ∘ state v r) (spinPair Q⁻¹ (c.a,c.atAngle θ)) ≤
      ENNReal.ofReal θ * ∫⁻ x in Ioc 0 θ, fieldCost (classicalField F) (traceCircle c Q v r x) := by
  let z := traceCircle c Q v r
  let w := fun x => arcVelocity r (turn Q⁻¹ (c.atAngle (x+π/2)))
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun x =>
    (trace_deriv c Q v r x).continuousAt
  have hw : Continuous w := arc_vel_cont c Q r
  have he (x : ℝ) : HasDerivAt z (w x) x := trace_deriv c Q v r x
  have hi := smooth_trace hf hc hw he ht
  have hz : z 0 = state v r (turn Q⁻¹ c.a) := by simp [z,traceCircle]
  rw [hz] at hi
  simp only [inc,spinPair,comp_apply]
  exact hi.trans (mul_le_mul_of_nonneg_left (lintegral_mono (step_tangent F c Q v r))
    (zero_le _))

end P23081.V3

