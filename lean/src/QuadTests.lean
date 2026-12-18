import SmoothedDensity
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def weight2 (v : Vel d) := 1 + ‖v‖^2
def FiniteTwo (f : Vel d → ℝ) := Integrable (fun x => f x * weight2 x)

structure MomentFree (f : Vel d → ℝ) : Prop where
  meas : Measurable f
  finite : FiniteTwo f
  zero : ∀ (a : ℝ) (b : Vel d) (c : ℝ), ∫ x, f x * quad a b c x = 0

@[fun_prop] theorem weight2_cont : Continuous (weight2 (d:=d)) := by unfold weight2; fun_prop
@[fun_prop] theorem quad_cont (a : ℝ) (b : Vel d) (c : ℝ) : Continuous (quad a b c) := by
  unfold quad; fun_prop

lemma weight2_one (v : Vel d) : 1 ≤ weight2 v := le_add_of_nonneg_right (sq_nonneg _)
lemma weight2_pos (v : Vel d) : 0 < weight2 v := one_pos.trans_le (weight2_one v)

lemma quad_bound (a : ℝ) (b : Vel d) (c : ℝ) (x : Vel d) :
    |quad a b c x| ≤ (|a| + ‖b‖ + |c|)*weight2 x := by
  have h := abs_real_inner_le_norm b x
  rw [quad,add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (le_mul_of_one_le_right (abs_nonneg _) (weight2_one _))
    (h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))))) ?_)
  · unfold weight2; nlinarith [sq_nonneg (‖x‖-1)]
  · rw [abs_mul,abs_of_nonneg (sq_nonneg ‖x‖)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)

variable {f : Vel d → ℝ}

theorem FiniteTwo.int (h : FiniteTwo f) : Integrable f := by
  have hm : Integrable (fun x => f x * weight2 x) := h
  have ht : AEStronglyMeasurable f volume := by
    have hh : Continuous (fun x : Vel d => (weight2 x)⁻¹) :=
      weight2_cont.inv₀ (fun x => (weight2_pos x).ne')
    convert hm.aestronglyMeasurable.mul hh.aestronglyMeasurable using 1
    funext x; simp [(weight2_pos x).ne']
  apply hm.mono ht
  exact Eventually.of_forall fun x => by
    rw [norm_mul, Real.norm_eq_abs (weight2 x),abs_of_pos (weight2_pos x)]
    exact le_mul_of_one_le_right (norm_nonneg _) (weight2_one _)

theorem FiniteTwo.test (h : FiniteTwo f) (a : ℝ) (b : Vel d) (c : ℝ) :
    Integrable (fun x => f x * quad a b c x) := by
  have hm : Integrable (fun x => f x * weight2 x) := h
  refine (hm.norm.const_mul (|a|+‖b‖+|c|)).mono'
    (h.int.aestronglyMeasurable.mul (quad_cont a b c).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul,norm_mul,Real.norm_eq_abs (quad _ _ _ _),
    Real.norm_eq_abs (weight2 x), abs_of_pos (weight2_pos x),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (quad_bound _ _ _ _) (norm_nonneg _)

lemma FiniteTwo.of_energy (h : Integrable f) (he : Integrable (fun x => ‖x‖^2 * f x)) :
    FiniteTwo f := by
  simpa only [FiniteTwo,weight2,mul_add,mul_one,mul_comm (f _) (‖_‖^2)] using h.add he

theorem M_finite [NeZero d] : FiniteTwo (maxwell (d:=d)) := FiniteTwo.of_energy M_int (M_power 2)

end P23081.V3

