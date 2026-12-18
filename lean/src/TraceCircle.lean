import LandauSlope
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open OrthogonalSpace
open scoped OrthogonalSpace

def traceCircle (c : GreatCircle d) (Q : Iso d) (v : Vel d) (r x : ℝ) :=
  state v r (turn Q⁻¹ (c.atAngle x))

lemma turn_orth (c : GreatCircle d) (Q : Iso d) (x : ℝ) :
    ⟪(turn Q⁻¹ (c.atAngle x)).val,(turn Q⁻¹ (c.atAngle (x+π/2))).val⟫ = 0 := by
  rw [turn_val,turn_val,LinearIsometryEquiv.inner_map_map,c.chord,
    add_sub_cancel_left,Real.cos_pi_div_two]

lemma circle_deriv (c : GreatCircle d) (x : ℝ) :
    HasDerivAt (fun y => (c.atAngle y).val) (c.atAngle (x+π/2)).val x := by
  have h := ((Real.hasDerivAt_cos x).smul_const c.a.val).add
    ((Real.hasDerivAt_sin x).smul_const c.b.val)
  simpa only [GreatCircle.atAngle,cos_add_pi_div_two,sin_add_pi_div_two] using h

lemma turn_deriv (c : GreatCircle d) (Q : Iso d) (x : ℝ) :
    HasDerivAt (fun y => (turn Q (c.atAngle y)).val)
      (turn Q (c.atAngle (x+π/2))).val x := by
  exact Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (circle_deriv c x)

lemma trace_deriv (c : GreatCircle d) (Q : Iso d) (v : Vel d) (r x : ℝ) :
    HasDerivAt (traceCircle c Q v r)
      (arcVelocity r (turn Q⁻¹ (c.atAngle (x+π/2)))) x := by
  have h := ((turn_deriv c Q⁻¹ x).const_smul r).const_smul ((2:ℝ)⁻¹)
  have hi := (hasDerivAt_const x v).add h
  have hj := (hasDerivAt_const x v).sub h
  simpa only [arcVelocity,Prod.smul_mk,smul_neg,zero_add,zero_sub,← smul_smul] using hi.prodMk hj

@[fun_prop] lemma trace_cont (c : GreatCircle d) (v : Vel d) (r : ℝ) :
    Continuous (fun a : Iso d × ℝ => traceCircle c a.1 v r a.2) :=
  (state_cont_right v r).comp (act_cont.comp
    (continuous_fst.inv.prodMk (c.cont.comp continuous_snd)))

end P23081.V3

