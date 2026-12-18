import FisherTrio
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ t : ℝ} {u v : Vel d} {p : Phase d}

def translated (t : ℝ) (u : Vel d) := displaced (cool t) u

lemma translated_pos (ht : 1 ≤ t) (u : Vel d) : PositiveC1 (translated t u) := by
  refine ⟨?_,fun x => cool_pos (zero_lt_one.trans_le ht) (x-u)⟩
  have h : ContDiff ℝ 1 (fun x : Vel d => t • (x-u)) :=
    (contDiff_id.sub contDiff_const).const_smul t
  unfold translated displaced cool maxwell
  have hi := ContDiff.norm_sq ℝ h
  exact contDiff_const.mul (contDiff_const.mul (hi.neg.div_const _).exp)

lemma translated_log (ht : 1 ≤ t) (u x : Vel d) :
    log (translated t u x) =
    d * log t + (-(d:ℝ)/2 * log (2*π) - t^2*‖x-u‖^2/2) :=
  cool_log (zero_lt_one.trans_le ht) _

lemma translated_slope (ht : 1 ≤ t) (u x y : Vel d) :
    HasDerivAt (fun a : ℝ => translated t u (x+a • y))
      (-(t^2)*⟪x-u,y⟫ * translated t u x) 0 := by
  have hv := (phase_line (x-u) y).norm_sq
  rw [zero_smul,add_zero] at hv
  have hl : HasDerivAt (fun a : ℝ => log (translated t u (x+a • y)))
      (-(t^2)*⟪x-u,y⟫) 0 := by
    simp_rw [translated_log ht,show ∀ a : ℝ, x + a • y - u = x - u + a • y from fun _ => by abel]
    convert (((hv.const_mul (t^2)).div_const 2).const_sub
      (-(d:ℝ)/2 * log (2*π))).const_add ((d:ℝ)*log t) using 1
    ring
  have hh := hl.exp
  simp only [zero_smul,add_zero,Real.exp_log ((translated_pos ht u).pos _)] at hh
  rwa [mul_comm (translated t u x)] at hh

def gaussianPair (t : ℝ) (u v : Vel d) := tensor2 (translated t u) (translated t v)

lemma gaussian_slope (ht : 1 ≤ t) (u v : Vel d) (p w : Phase d) :
    fderiv ℝ (gaussianPair t u v) p w =
      -(t^2) * (⟪p.1-u,w.1⟫+⟪p.2-v,w.2⟫) * gaussianPair t u v p := by
  have hp := (translated_pos ht u).tensor (translated_pos ht v)
  have hx := line_value (hp.smooth.differentiable le_rfl) p w
  have hh := (translated_slope ht u p.1 w.1).fun_mul (translated_slope ht v p.2 w.2)
  refine (hx.unique hh).trans ?_
  simp only [zero_smul,add_zero,gaussianPair,tensor2]
  ring

end P23081.V3

