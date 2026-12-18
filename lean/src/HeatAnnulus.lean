import HeatShellField
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {W : ℝ → ℝ}

theorem heat_annulus (hd : 2 ≤ d) (hw : Profile W) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a R : ℝ}, HeatTest a R → 4*((d:ℝ)+6) ≤ R →
      ENNReal.ofReal (c * (a*R^2*W R)) ≤ entropy W (heatTest (d:=d) a R) := by
  obtain ⟨E,hE,he⟩ := hw.comp
  have he' := zero_lt_one.trans_le hE
  have hv := ballVol_pos d (by norm_num : (0:ℝ)<1/2)
  have hh : 0 < heatFloor d := exp_pos _
  refine ⟨ballVol d (1/2) * (heatFloor d/(4*E)),by positivity,?_⟩
  intro a R h hr
  have hp := h.warm
  obtain ⟨u,hu⟩ := flight_center hd (by positivity : 0 ≤ 3*R/2)
  let B := heatFloor d/(4*E)*(a*R^2*W R)
  apply le_trans (b:=∫⁻ _x in Metric.closedBall u (R/2), ENNReal.ofReal ((R⁻¹)^d*B))
  · rw [setLIntegral_const,heat_volume u hp,mul_assoc (ballVol d (1/2)),
      ENNReal.ofReal_mul hv.le,ballVol_ofReal,← mul_assoc (ENNReal.ofReal _),
      mul_comm _ (ENNReal.ofReal (R^d)),← ENNReal.ofReal_mul (by positivity : 0 ≤ R^d),
      ← mul_assoc (R^d),← mul_pow,mul_inv_cancel₀ hp.ne',one_pow,one_mul]
    exact le_of_eq (mul_comm _ _)
  refine le_trans (setLIntegral_mono' measurableSet_closedBall ?_)
    (setLIntegral_le_lintegral _ _)
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm] at hx
  have ha := norm_le_norm_sub_add u x
  rw [norm_sub_rev] at ha
  exact ENNReal.ofReal_le_ofReal (h.shell_field hr hw hE he
    (by linarith) (by linarith [norm_le_norm_sub_add x u]))
end P23081.V3

