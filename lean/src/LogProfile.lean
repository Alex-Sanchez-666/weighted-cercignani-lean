import TableProfiles
import AngularSharp
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def logWeight (q a x : ℝ) := (1+x)^q * (log (exp 1 + x))^a
def powLog (q a x : ℝ) := x^q * (log x)^a

variable {x y : ℝ}

lemma shifted_log (hx : 0 ≤ x) : 1 ≤ log (exp 1 + x) := by
  simpa only [log_exp] using log_le_log (exp_pos 1) (le_add_of_nonneg_right hx)

lemma log_double (hx₀ : 0 ≤ x) (hx : 1 ≤ y) (h : x ≤ 2*y) :
    log (exp 1+x) ≤ 2*log (exp 1+y) := by
  have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have hn : 0 < exp 1+y := by linarith
  rw [← show log ((exp 1+y)^2) = 2*log (exp 1+y) by rw [Real.log_pow]; norm_num]
  exact log_le_log (by positivity) (by nlinarith)

lemma logWeight_radial (q a : ℝ) : Radial (logWeight q a) := by
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 < logWeight q a x := by
    have := zero_lt_one.trans_le (shifted_log hx)
    unfold logWeight
    positivity
  have hm : Measurable (logWeight q a) := by unfold logWeight; fun_prop
  refine ⟨⟨hm,fun x hx => hp x (zero_le_one.trans hx),2^|q| * 2^|a|,
    one_le_mul_of_one_le_of_one_le (one_le_rpow (by norm_num) (abs_nonneg _))
      (one_le_rpow (by norm_num) (abs_nonneg _)),?_⟩,hp,?_⟩
  · intro x y hx hy h₁ h₂
    have hx' := zero_le_one.trans hx
    have hy' := zero_le_one.trans hy
    have hx'' := shifted_log hx'
    have hy'' := shifted_log hy'
    rw [logWeight,logWeight,mul_mul_mul_comm ((2:ℝ)^|q|)]
    exact mul_le_mul (power_close q (by linarith) (by linarith) (by linarith) (by linarith))
      (power_close a hx'' hy'' (log_double hx' hy h₁) (log_double hy' hx h₂))
      (Real.rpow_nonneg (zero_le_one.trans hx'') _) (by positivity)
  intro R
  have hc : ContinuousOn (logWeight q a) (Icc 0 R) := by
    intro x hx
    have := zero_lt_one.trans_le (shifted_log hx.1)
    have hh := hx.1
    unfold logWeight
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch:=positivity)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
  exact ⟨C,fun x hx hy => hC (mem_image_of_mem _ ⟨hx,hy⟩)⟩

end P23081.V3

