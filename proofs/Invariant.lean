import Nonlinear
open MeasureTheory Real Set Filter Topology
namespace P23081

abbrev Coeff := ℝ × R3 × ℝ
noncomputable def mode (a : Coeff) (x : R3) :=
  a.1 + inner ℝ a.2.1 x + a.2.2*‖x‖^2

theorem speed_one (x : R3) : 1 ≤ speed x := by unfold speed; simp
theorem speed_pos (x : R3) : 0 < speed x := zero_lt_one.trans_le (speed_one _)

theorem weightInt (t : ℝ) : Integrable (fun x : R3 => M x * speed x ^ t) := by
  let c := √(2/π)/(4*π)
  have hc : 0 < c := by unfold c; positivity
  have hi := gaussianMoment (by norm_num : (-3:ℝ) < 0) (by norm_num : (0:ℝ) < 1/2)
  have hj := gaussianMoment (show -3 < |t| by linarith [abs_nonneg t]) (by norm_num : (0:ℝ) < 1/2)
  apply ((hi.add hj).const_mul (c*2^|t|)).mono'
  · unfold M gaussian speed; fun_prop
  filter_upwards with x
  have hp : speed x^t ≤ (2:ℝ)^|t| * (1+‖x‖^|t|) := by
    apply (rpow_le_rpow_of_exponent_le (speed_one x) (le_abs_self t)).trans
    rcases le_total ‖x‖ 1 with h|h
    · have hh : speed x ≤ 2 := by unfold speed; linarith
      apply (rpow_le_rpow (speed_pos x).le hh (abs_nonneg t)).trans
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    have hh : speed x ≤ 2*‖x‖ := by unfold speed; linarith
    apply (rpow_le_rpow (speed_pos x).le hh (abs_nonneg t)).trans
    rw [mul_rpow (by norm_num) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Mpos x).le (rpow_nonneg (speed_pos _).le _))]
  apply (mul_le_mul_of_nonneg_left hp (Mpos x).le).trans
  simp only [rpow_zero,one_mul,M,gaussian,c,Pi.add_apply]
  rw [show -(‖x‖^2/2) = -(1/2)*‖x‖^2 by ring]
  exact le_of_eq (by ring)

theorem modeBound (a : Coeff) (x : R3) : |mode a x| ≤ ‖a‖ * speed x ^ 2 := by
  have ha := norm_fst_le a
  have hb := (norm_fst_le a.2).trans (norm_snd_le a)
  have hc := (norm_snd_le a.2).trans (norm_snd_le a)
  rw [Real.norm_eq_abs] at ha hc
  unfold mode speed
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖x‖)]
  have hi := (abs_real_inner_le_norm a.2.1 x).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  nlinarith [abs_add_le a.1 (inner ℝ a.2.1 x),mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖),
    mul_nonneg (norm_nonneg a) (norm_nonneg x)]

theorem modeCont (a : Coeff) : Continuous (mode a) := by unfold mode; fun_prop

theorem majorMode {a : Coeff} {B : ℝ} (ha : ‖a‖ ≤ B) (t : ℝ) (x : R3) :
    ‖M x * speed x^t * mode a x ^ 2‖ ≤ B^2 * (M x * speed x^(t+4)) := by
  have hp := speed_pos x
  have hm := Mpos x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := (modeBound a x).trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ M x * speed x^t)).trans
  rw [rpow_add hp,show speed x^(4:ℝ) = speed x^4 by norm_cast]
  exact le_of_eq (by ring)

theorem modeInt (t : ℝ) (a : Coeff) :
    Integrable (fun x : R3 => M x * speed x^t * mode a x ^ 2) := by
  apply ((weightInt (t+4)).const_mul (‖a‖^2)).mono'
  · unfold M gaussian speed mode; fun_prop
  exact Eventually.of_forall (majorMode le_rfl t)

theorem modeEnergyContinuous (t : ℝ) :
    ContinuousOn (fun a : Coeff => energy t (mode a)) (Metric.sphere 0 1) := by
  unfold energy
  apply continuousOn_of_dominated _ _ ((weightInt (t+4)).const_mul ((1:ℝ)^2))
  · filter_upwards with x
    apply Continuous.continuousOn
    unfold mode; fun_prop
  · intro a _
    exact (modeInt t a).aestronglyMeasurable
  · intro a ha
    rw [Metric.mem_sphere,dist_zero_right] at ha
    exact Eventually.of_forall (majorMode ha.le t)
end P23081
