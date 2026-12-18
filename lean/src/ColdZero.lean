import ColdNormal
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {t : ℝ} {x y : Vel d}

lemma cool_log (ht : 0 < t) (x : Vel d) :
    log (cool t x) = d * log t + (-(d:ℝ)/2 * log (2*π) - t^2*‖x‖^2/2) := by
  rw [cool,log_mul (by positivity) (maxwell_pos _).ne',log_pow,
    log_maxwell_eq,norm_smul,Real.norm_of_nonneg ht.le,mul_pow]
  ring

lemma cool_upper (ht : 1 ≤ t) (x : Vel d) : cool t x ≤ t^d * maxwell x := by
  have hp := zero_lt_one.trans_le ht
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold maxwell
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,norm_smul,Real.norm_of_nonneg hp.le,mul_pow]
  linarith [le_mul_of_one_le_left (sq_nonneg ‖x‖) (one_le_pow₀ ht (n:=2))]

lemma cool_pair (ht : 0 < t) {p p' : Phase d} {r θ : ℝ} (h : Flight p p' r θ) :
    tensor2 (cool t) (cool t) p = tensor2 (cool t) (cool t) p' := by
  have hp (p : Phase d) : 0 < tensor2 (cool t) (cool t) p :=
    mul_pos (cool_pos ht _) (cool_pos ht _)
  rw [← Real.exp_log (hp p),← Real.exp_log (hp p'),Real.exp_eq_exp]
  simp only [tensor2,log_mul (cool_pos ht _).ne' (cool_pos ht _).ne',cool_log ht]
  linarith only [congrArg (fun z : ℝ => t^2*z) h.conserved]

lemma cold_free {b : Kernel} (hb : AngularFamily d b) (γ : ℝ)
    {f : Vel d → ℝ} (hf : Measurable f) (hp : ∀ x, 0 < f x)
    (ht : 0 < t) {c : ℝ} (hc : 0 ≤ c) :
    PairBudget (coupled γ b) f (c • cool t) (c • cool t) 0 := by
  have hh : CoversLoss f (tensor2 (cool t) (cool t)) 0 logCost := by
    intro p p' r θ he hx
    rw [Pi.zero_apply,mul_zero,cool_pair ht he]
    exact supporting_falling (mul_pos (hp _) (hp _)) hx
      (mul_pos (cool_pos ht _) (cool_pos ht _)).le le_rfl
  have hu := hh.bound hb (log_charge d b) γ hf
    (tensor_meas (cool_cont _).measurable (cool_cont _).measurable) measurable_const
  have hi : PairBudget (coupled γ b) f (cool t) (cool t) 0 :=
    ⟨le_rfl,by simpa [invoice] using hu⟩
  simpa using (hi.sleft hc).sright hc

end P23081.V3

