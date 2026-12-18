import LocalVariance
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
variable {u : Vel d → ℝ} {x y : Vel d} {s a R ε : ℝ}

lemma small_local (hu : SqInt u) (hs : 0 < s) (ha : 0 < a) (hx : x ∈ ball y s)
    (hm : |localMean s u y| ≤ ballVol d s * √a / 2) :
    volBall d s * ENNReal.ofReal ((u x)^2) ≤
      2 * oscillation u s x + volBall d s * ENNReal.ofReal a := by
  have hi := local_scalar (ballVol_pos d hs).le ha.le hm (local_variance hu x y s)
  have hn := integral_nonneg (μ:=volume.restrict (closedBall y s))
    (f:=fun z => (u z-u x)^2) (fun _ => sq_nonneg _)
  have hh := ENNReal.ofReal_le_ofReal hi
  rw [ENNReal.ofReal_mul (ballVol_pos d hs).le,ENNReal.ofReal_add
    (by positivity) (by have := ballVol_pos d hs; positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (ballVol_pos d hs).le,ballVol_ofReal,
    ofReal_integral_eq_lintegral_ofReal (local_square hu x y s)
      (Eventually.of_forall fun _ => sq_nonneg _)] at hh
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (zero_le _)) le_rfl)
  rw [oscillation_ball]
  apply lintegral_mono_set
  intro z hz
  rw [mem_closedBall]
  have hi' := (mem_closedBall.mp hz)
  have hx' := mem_ball.mp hx
  linarith [dist_triangle z y x,dist_comm x y]

lemma oscillation_total (hu : SqInt u) {e : ℝ} (hh : ∀ h : Vel d, ‖h‖ ≤ 2*s →
    mass2 (slide h u-u) ≤ e) :
    (∫⁻ x, oscillation u s x) ≤ ENNReal.ofReal e * volBall d (2*s) := by
  have := hu.meas
  unfold oscillation
  rw [lintegral_lintegral_swap (by unfold uncurry; fun_prop),volBall,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with h h'
  change sqCost (slide h u-u) ≤ ENNReal.ofReal e
  rw [((hu.slide h).sub hu).cost]
  exact ENNReal.ofReal_le_ofReal (hh h (mem_closedBall_zero_iff.mp h'))

end P23081.V3

