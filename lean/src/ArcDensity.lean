import AxisPlane
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

theorem polar_ray [NeZero d] (k : Dir d) {g f : ℝ → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f) :
    (∫⁻ x : Vel d, g ‖x‖ * f (arccos (inner ℝ k.val x / ‖x‖))) =
      (∫⁻ r, g r.val ∂rays d) * ∫⁻ σ, f (arc (k,σ)) ∂surf d := by
  rw [radial_split (d:=d) (by fun_prop),← lintegral_mul_const _ (by fun_prop)]
  apply lintegral_congr; intro r
  dsimp only
  rw [← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr; intro σ
  have hr : 0 < r.val := r.property
  rw [real_inner_smul_right, norm_smul,unit_dir,mul_one,Real.norm_eq_abs,abs_of_pos hr,
    mul_div_cancel_left₀ _ hr.ne']
  rfl

def onBall : ℝ → ℝ≥0∞ := (Iio 1).indicator (fun _ => 1)
theorem onBall_meas : Measurable onBall := measurable_const.indicator measurableSet_Iio
theorem ball_ray (d : ℕ) :
    (∫⁻ r, onBall r.val ∂rays (d+1)) = ENNReal.ofReal (1 / ((d:ℝ)+1)) := by
  let u : Radius := ⟨1,show (0:ℝ) < 1 by norm_num⟩
  have h : (fun r : Radius => onBall r.val) = (Iio u).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext r; simp only [onBall,indicator, mem_Iio]
    rfl
  rw [h,lintegral_indicator measurableSet_Iio]
  simp [rays,Measure.volumeIoiPow_apply_Iio,u]

theorem arc_integral_succ [NeZero d] (k : Dir (d+1)) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ σ, f (arc (k,σ)) ∂surf (d+1)) =
      surf d univ * ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ^(d-1)) * f θ := by
  have h := (polar_ray (axis d) onBall_meas hf).symm.trans
    (polar_plane (d:=d) onBall_meas hf)
  have hr := rays_int (d+1) onBall_meas
  rw [Nat.add_sub_cancel] at hr
  rw [← hr,ball_ray,mul_left_comm] at h
  rw [arc_congr k (axis d) hf]
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp h

theorem arc_integral (hd : 2 ≤ d) (k : Dir d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ σ, f (arc (k,σ)) ∂surf d) =
      surf (d-1) univ * ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ^(d-2)) * f θ := by
  cases d with
  | zero => omega
  | succ n =>
    haveI : NeZero n := ⟨by omega⟩
    exact arc_integral_succ k hf

end P23081.V3

