import GasMild
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem freeControl {T : ℝ} : GasControl freeCloud T gasRadius := by
  refine ⟨gasRadiusPos.le,?_,fun t ht x v => ?_⟩
  · apply Continuous.measurable
    unfold freeCloud M gaussian
    fun_prop
  exact (freeBound t ht x v).trans (mul_le_mul_of_nonneg_right
    (by unfold gasRadius; linarith [cloudConstPos]) (exp_pos _).le)

variable {T e H : ℝ} {h : R3 → ℝ} {f : GasField}
theorem GasMild.delta (hf : GasMild h e T f) (t : ℝ) (ht : t ∈ Icc 0 T) (x v : R3) :
    f t x v - freeCloud t x v = freeCloud t x v*(e*h v) +
    (duhamel f f t x v - duhamel freeCloud freeCloud t x v) := by
  have hz := freeMild t x v
  rw [(cloudTravel t 0 x v).2] at hz
  rw [hf.law t ht,initialCloud,(cloudTravel t 0 x v).2,perturb]
  linarith

theorem GasMild.close (ht : GasTime T) (hf : GasMild h e T f) (hH : 0 ≤ H)
    (hh : ∀ v, |h v| ≤ H) : GasBound (f-freeCloud) T (2*(cloudConst*(|e| *H))) := by
  let E := cloudConst*(|e| *H)
  have he : 0 ≤ E := mul_nonneg cloudConstPos.le (by positivity)
  have hr := gasRadiusPos
  have hb (n : ℕ) : GasBound (f-freeCloud) T (2*E+2*gasRadius*(1/2)^n) := by
    induction n with
    | zero =>
      intro t ha x v
      simp only [Pi.sub_apply,pow_zero,mul_one]
      refine (abs_sub _ _).trans ((add_le_add (hf.control.bound t ha x v)
        (freeControl.bound t ha x v)).trans ?_)
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith
    | succ n ih =>
      have hd := gasSub hf.control.meas (freeControl (T := T)).meas (by positivity) ih
      intro t ha x v
      have hu : |freeCloud t x v*(e*h v)| ≤ E*envelopeY t x v := by
        rw [abs_mul,abs_mul]
        exact (mul_le_mul (freeBound t ha x v)
          (mul_le_mul_of_nonneg_left (hh v) (abs_nonneg e)) (by positivity)
          (mul_pos cloudConstPos (exp_pos _)).le).trans_eq (by unfold E; ring)
      simp only [Pi.sub_apply]
      rw [hf.delta t ha]
      refine (abs_add_le _ _).trans ((add_le_add hu
        (duhamelDiff hf.control freeControl hd ht.small t ha x v)).trans ?_)
      rw [← add_mul,pow_succ]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith [mul_le_mul_of_nonneg_right ht.rate hd.pos]
  intro t ha x v
  have hp : Tendsto (fun n : ℕ => (2*E+2*gasRadius*(1/2)^n)*envelopeY t x v) atTop
      (𝓝 (2*E*envelopeY t x v)) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num)).const_mul (2*gasRadius)).const_add (2*E)).mul_const (envelopeY t x v)
  exact ge_of_tendsto hp (Eventually.of_forall fun n => hb n t ha x v)

theorem GasMild.firstOrder (ht : GasTime T) (hf : GasMild h e T f) (hH : 0 ≤ H)
    (hh : ∀ v, |h v| ≤ H) (he : 0 < e) :
    GasBound (fun t x v => (f t x v - freeCloud t x v)/e - freeCloud t x v*h v)
      T (4*gasRate T*gasRadius*cloudConst*H) := by
  have := cloudConstPos
  have hd := gasSub hf.control.meas (freeControl (T := T)).meas (by positivity) (hf.close ht hH hh)
  intro t ha x v
  dsimp only
  rw [hf.delta t ha,show ∀ a b c : ℝ, (a*(e*b)+c)/e-a*b = c/e from
    fun a b c => by field_simp; ring,abs_div,abs_of_pos he]
  apply (div_le_iff₀ he).mpr
  refine (duhamelDiff hf.control freeControl hd ht.small t ha x v).trans_eq ?_
  rw [abs_of_pos he]
  ring
end P23081
