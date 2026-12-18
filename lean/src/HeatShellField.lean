import HeatShell
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {a R E : ℝ} {W : ℝ → ℝ} {x : Vel d}

lemma HeatTest.shell_field (h : HeatTest a R) (hr : 4*((d:ℝ)+6) ≤ R)
    (hw : Profile W) (he : 1 ≤ E) (hd : dyad W E)
    (hl : R ≤ ‖x‖) (hu : ‖x‖ ≤ 2*R) :
    (R⁻¹)^d * ((heatFloor d/(4*E)) * (a*R^2*W R)) ≤
      W ‖x‖ * maxwell x * phi (heatTest a R x / maxwell x) := by
  have hp := h.warm
  have ha := h.mass.1
  have hv : 0 < heatFloor d := exp_pos _
  have hk := h.shell_log hr hl hu
  have hm := maxwell_pos x
  have hs : 0 < heatTest a R x := h.pos x
  have hx := h.radius.trans hl
  have h₁ : a*((R⁻¹)^d * heatFloor d)*(R^2/4) ≤
      maxwell x * phi (heatTest a R x / maxwell x) := by
    rw [phi,mul_add,mul_sub,← mul_assoc (maxwell x) (heatTest a R x / maxwell x),
      mul_div_cancel₀ _ hm.ne']
    unfold logRatio at hk
    linarith only [hm,mul_le_mul_of_nonneg_left hk hs.le,
      mul_le_mul_of_nonneg_right (h.hot_lower hu) (by positivity : 0 ≤ R^2/4)]
  have h₂ : W R/E ≤ W ‖x‖ := by
    rw [div_le_iff₀ (zero_lt_one.trans_le he),mul_comm]
    exact hd _ _ h.radius hx (by linarith) hu
  rw [mul_assoc (W _)]
  apply le_trans _ (mul_le_mul h₂ h₁ (by positivity) (hw.pos _ hx).le)
  exact le_of_eq (by ring)

lemma heat_volume (u : Vel d) (hr : 0 < R) :
    volume (Metric.closedBall u (R/2)) = ENNReal.ofReal (R^d) * volBall d (1/2) := by
  rw [volBall,Measure.addHaar_closedBall volume u (by positivity),
    Measure.addHaar_closedBall volume _ (by norm_num),show Module.finrank ℝ (Vel d) = d by simp,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← mul_pow]
  simp [div_eq_mul_inv]
end P23081.V3

