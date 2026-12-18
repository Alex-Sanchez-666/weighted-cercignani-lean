import IntervalEnergy
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open TimeMesh
variable {a b c : ℝ} {h : ℝ → ℝ}

lemma ac_factor (a b c : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => exp (c*t)) a b := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => exp (c*t)) := by fun_prop
  have hi := (hc.continuous_deriv le_rfl).nnnorm
  obtain ⟨C,hC⟩ := (isCompact_uIcc (a:=a) (b:=b)).bddAbove_image hi.continuousOn
  exact (convex_uIcc a b).lipschitzOnWith_of_nnnorm_deriv_le (C:=C)
    (fun x _ => hc.differentiable le_rfl x) (fun x hx => hC (mem_image_of_mem _ hx))
    |>.absolutelyContinuousOnInterval

lemma ac_decay (hab : a ≤ b) (ha : AbsolutelyContinuousOnInterval h a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b),
      HasDerivAt h (deriv h t) t ∧ deriv h t ≤ -c*h t) :
    h b ≤ h a * exp (-c*(b-a)) := by
  have hs : Falling (fun t => exp (c*t) * h t) a b := by
    filter_upwards [hd] with t ht
    have he := (((hasDerivAt_id' t).const_mul c).exp).fun_mul ht.1
    rw [he.deriv]
    refine ⟨he,?_⟩
    simp only [mul_one]
    linarith only [mul_le_mul_of_nonneg_left ht.2 (exp_pos (c*t)).le]
  have hx := decreases hab hs ((ac_factor a b c).fun_mul ha)
  rw [show -c*(b-a) = c*a-c*b by ring, Real.exp_sub, ← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  linarith only [hx]

end P23081.V3

