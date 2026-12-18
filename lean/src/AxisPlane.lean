import SplitAxis
import HalfPolar
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def orthoLength (x : Vel (d+1)) := ‖(axes x).2‖
theorem axis_plane [NeZero d] {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : Vel (d+1), F (inner ℝ (axis d).val x, orthoLength x)) =
    surf d univ * ∫⁻ r in Ioi (0:ℝ), ∫⁻ θ in Ioo 0 π,
      ENNReal.ofReal r * (ENNReal.ofReal ((r * sin θ)^(d-1)) * F (r * cos θ,r * sin θ)) := by
  let G := fun p : ℝ × Vel d => F (p.1,‖p.2‖)
  have hg : Measurable G := by unfold G; fun_prop
  let h := fun p : ℝ × ℝ => ENNReal.ofReal (p.2^(d-1)) * F p
  have hm : Measurable h := by unfold h; fun_prop
  simp_rw [axes_dot]
  refine (axes_preserves.lintegral_comp hg).trans ?_
  rw [show (volume : Measure (ℝ × Vel d)) = volume.prod volume from rfl,lintegral_prod G hg.aemeasurable]
  refine Eq.trans ?_ (congrArg (surf d univ * ·) (halfPolar hm))
  dsimp only
  rw [← lintegral_const_mul' _ _ (surf_finite d)]
  apply lintegral_congr; intro t
  exact radial_lintegral (d:=d) (f:=fun y => F (t,y)) (hF.comp (measurable_const.prodMk measurable_id))

theorem jac_sin [NeZero d] {r θ : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * ENNReal.ofReal ((r*sin θ)^(d-1)) =
    ENNReal.ofReal (r^d) * ENNReal.ofReal (sin θ^(d-1)) := by
  rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hr.le _),← mul_assoc,
      ← ENNReal.ofReal_mul hr.le,← pow_succ',Nat.sub_add_cancel (NeZero.one_le : 1 ≤ d)]

theorem recover_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) :
    √((r*cos θ)^2 + (r*sin θ)^2) = r ∧ arccos (r*cos θ / r) = θ := by
  rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one,Real.sqrt_sq hr.le,
      mul_div_cancel_left₀ _ hr.ne',arccos_cos hθ.1.le hθ.2.le]
  exact ⟨rfl,rfl⟩

def testPolar (g f : ℝ → ℝ≥0∞) (p : ℝ × ℝ) :=
  g (√(p.1^2 + p.2^2)) * f (arccos (p.1 / √(p.1^2 + p.2^2)))

theorem polar_plane [NeZero d] {g f : ℝ → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f) :
    (∫⁻ x : Vel (d+1), g ‖x‖ * f (arccos (inner ℝ (axis d).val x / ‖x‖))) =
    surf d univ * ((∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^d) * g r) *
       ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ^(d-1)) * f θ) := by
  have hm : Measurable (testPolar g f) := by unfold testPolar; fun_prop
  have he (x : Vel (d+1)) :
      testPolar g f (inner ℝ (axis d).val x, orthoLength x) =
        g ‖x‖ * f (arccos (inner ℝ (axis d).val x / ‖x‖)) := by
    simp only [testPolar,axes_dot,orthoLength,← axes_sq]
  simp_rw [← he]
  rw [axis_plane hm]
  congr 1
  rw [← lintegral_mul_const _ (by fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioi; intro r hr
  dsimp only
  rw [← lintegral_const_mul _ (by fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioo; intro θ hθ
  simp only [testPolar,(recover_polar hr hθ).1,(recover_polar hr hθ).2]
  rw [← mul_assoc, jac_sin hr]
  ac_rfl

end P23081.V3

