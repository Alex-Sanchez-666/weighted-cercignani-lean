import EnergyThreshold
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def countKick (x : ℝ) := min 1 (x^2)
def logKick (x : ℝ) := log (1+x^2)

structure KickShape (F : ℝ → ℝ) : Prop where
  meas : Measurable F
  lower : ∀ x, countKick x / 2 ≤ F x
  upper : ∀ x, F x ≤ x^2
  large : ∀ x, 1 ≤ x → ∀ q : ℝ, 0 < q → F x ≤ (1+2/q)*x^q

variable {x q : ℝ} {F : ℝ → ℝ}

lemma KickShape.nonneg (h : KickShape F) (x : ℝ) : 0 ≤ F x :=
  (by unfold countKick; positivity : 0 ≤ countKick x / 2).trans (h.lower x)

lemma count_shape : KickShape countKick := by
  refine ⟨by unfold countKick; fun_prop,?_,fun _ => min_le_right _ _,?_⟩
  · intro x; have : 0 ≤ countKick x := by unfold countKick; positivity
    linarith
  intro x hx q hq
  exact (min_le_left _ _).trans (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (Real.one_le_rpow hx hq.le))

lemma log_below (x : ℝ) : countKick x/2 ≤ logKick x := by
  have hp : 0 < 1+x^2 := by positivity
  apply le_trans _ (one_sub_inv_le_log_of_pos hp)
  rw [← one_div,le_sub_comm,div_le_iff₀ hp]
  unfold countKick
  rcases le_total 1 (x^2) with h|h
  · rw [min_eq_left h]; linarith
  rw [min_eq_right h]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)]

lemma log_shape : KickShape logKick := by
  refine ⟨by unfold logKick; fun_prop,log_below,?_,?_⟩
  · intro x
    exact (log_le_sub_one_of_pos (by positivity : 0 < 1+x^2)).trans (by linarith)
  intro x hx q hq
  have hp := zero_lt_one.trans_le hx
  apply le_trans (Real.log_le_log (show 0 < 1+x^2 by positivity)
    (show 1+x^2 ≤ 2*x^2 by nlinarith))
  rw [log_mul (by norm_num) (by positivity),log_pow]
  have h₁ : log 2 ≤ x^q := (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans
    (by linarith [Real.one_le_rpow hx hq.le])
  norm_num
  rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hp.le hq) (by norm_num))

def angularValue (μ : Measure ℝ) (F : ℝ → ℝ) (s : ℝ) := ∫ θ, F (s*θ) ∂μ

lemma count_value (μ : Measure ℝ) : angularValue μ countKick = H μ := by
  funext s; simp only [angularValue,H,countKick,mul_pow]

lemma log_value (μ : Measure ℝ) : angularValue μ logKick = J μ := by
  funext s; simp only [angularValue,J,logKick,mul_pow]

end P23081.V3

