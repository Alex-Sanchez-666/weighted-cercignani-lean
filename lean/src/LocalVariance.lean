import BallTests
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
variable {u : Vel d → ℝ} {x y : Vel d} {s a : ℝ}

lemma local_square (hu : SqInt u) (x y : Vel d) (s : ℝ) :
    IntegrableOn (fun z => (u z-u x)^2) (closedBall y s) := by
  have h := hu.int.integrableOn.sub (((hu.ball_int y s).const_mul (2*u x)))
  have hc : IntegrableOn (fun _ => (u x)^2) (closedBall y s) := integrableOn_const measure_closedBall_lt_top.ne
  have hi := h.add hc
  unfold IntegrableOn
  convert hi using 1
  funext z
  change (u z-u x)^2 = (u z)^2 - 2*u x*u z + (u x)^2
  ring

lemma local_variance (hu : SqInt u) (x y : Vel d) (s : ℝ) :
    ballVol d s * (u x)^2 - 2*u x * localMean s u y ≤
    ∫ z in closedBall y s, (u z - u x)^2 := by
  have h := (hu.ball_int y s).const_mul (2*u x)
  have h' : IntegrableOn (fun _ => (u x)^2) (closedBall y s) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have he := integral_mono (h'.sub h) (local_square hu x y s)
    (show (fun _ => (u x)^2) - (fun z => 2*u x*u z) ≤ (fun z => (u z-u x)^2) from
      fun z => by simp only [Pi.sub_apply]; nlinarith [sq_nonneg (u z)])
  simp only [Pi.sub_apply] at he
  rw [integral_sub h' h,setIntegral_const,Measure.real,volBall_center,smul_eq_mul,integral_const_mul] at he
  exact he

lemma local_scalar {V w z I : ℝ} (hv : 0 ≤ V) (ha : 0 ≤ a)
    (hz : |z| ≤ V*√a/2) (hi : V*w^2 - 2*w*z ≤ I) :
    V*w^2 ≤ 2*I + V*a := by
  have hh := mul_le_mul_of_nonneg_left hz (abs_nonneg w)
  rw [← abs_mul] at hh
  have he := mul_nonneg hv (sq_nonneg (|w|-√a))
  rw [sub_sq,sq_abs,sq_sqrt ha] at he
  linarith [le_abs_self (w*z)]

def oscillation (u : Vel d → ℝ) (s : ℝ) (x : Vel d) :=
  ∫⁻ h in closedBall (0:Vel d) (2*s), ENNReal.ofReal ((u (x+h) - u x)^2)

lemma oscillation_ball (u : Vel d → ℝ) (x : Vel d) (s : ℝ) :
    oscillation u s x =
      ∫⁻ z in closedBall x (2*s), ENNReal.ofReal ((u z - u x)^2) := by
  rw [oscillation,← lintegral_indicator measurableSet_closedBall,
    ← lintegral_indicator measurableSet_closedBall]
  rw [← lintegral_add_left_eq_self ((closedBall x (2*s)).indicator
    (fun z => ENNReal.ofReal ((u z-u x)^2))) x]
  apply lintegral_congr; intro h
  simp only [indicator,mem_closedBall,dist_eq_norm,sub_zero,add_sub_cancel_left]

end P23081.V3

