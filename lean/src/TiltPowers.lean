import TiltExpansion
open MeasureTheory Real Set Filter Topology Asymptotics
open scoped ContDiff
namespace P23081

theorem expApprox (A : ℝ) : (fun e : ℝ =>
    (1 - (A:ℂ)*e^2) - (↑(exp (-A*e^2)):ℂ)) =o[𝓝 0] fun e => e^2 := by
  apply isLittleO_iff.mpr
  intro c hc
  have h₁ : Tendsto (fun e : ℝ => |-A*e^2|) (𝓝 0) (𝓝 0) := by
    simpa using (((continuousAt_id (x := (0:ℝ))).tendsto.pow 2).const_mul (-A)).abs
  have h₂ : Tendsto (fun e : ℝ => A^2*e^2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).tendsto.pow 2).const_mul (A^2)
  filter_upwards [h₁.eventually (gt_mem_nhds zero_lt_one),h₂.eventually (gt_mem_nhds hc)] with e he ht
  have h := Real.abs_exp_sub_one_sub_id_le he.le
  rw [show 1 - (A:ℂ)*e^2 - ↑(exp (-A*e^2)) =
    -(↑(exp (-A*e^2)-1-(-A*e^2) : ℝ):ℂ) by push_cast; ring,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg e)]
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right ht.le (sq_nonneg e)])

theorem tiltApprox {h : R3 → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hm : (∫ x, M x*h x) = 0) (hI : 0 < energy 0 h) (t : ℝ) :
    (fun e : ℝ => singleTilt h t e - (↑(exp (-exponent t (energy 0 h)*e^2)):ℂ))
      =o[𝓝 0] fun e => e^2 := by
  simpa only [Pi.add_apply,sub_add_sub_cancel] using
    (singleExpansion hs hc hm hI t).add (expApprox (exponent t (energy 0 h)))

theorem unitPowerDiff {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n-y^n‖ ≤ (n:ℝ)*‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show x^n*x-y^n*y = (x^n-y^n)*x + y^n*(x-y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_add,Nat.cast_one]
    have h := mul_le_of_le_one_right (norm_nonneg (x^n-y^n)) hx
    have g := mul_le_of_le_one_left (norm_nonneg (x-y)) (pow_le_one₀ (norm_nonneg y) hy (n := n))
    linarith

theorem expLipschitz {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |exp a - exp b| ≤ |a-b| := by
  have aux {x y : ℝ} (hx : x ≤ 0) : exp x - exp y ≤ |x-y| := by
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (exp_pos x).le
    rw [← exp_add,show x+(y-x) = y by ring] at ht
    have hu := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (exp_pos x).le
    linarith [mul_le_of_le_one_left (abs_nonneg (x-y)) (exp_le_one_iff.mpr hx)]
  exact abs_le.mpr ⟨by linarith [aux (y := a) hb,abs_sub_comm a b],aux ha⟩
end P23081
