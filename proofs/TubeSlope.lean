import TubeDet
open MeasureTheory Real Set Filter
namespace P23081
noncomputable section

def tubeNormal (z : R3) := ‖z‖⁻¹ • z
def tubePoint (a v : R3) (d : ℝ) (z : R3) :=
  a + ‖z‖ • v - d • tubeNormal z

theorem tubeUnit {z : R3} (hz : z ≠ 0) : ‖tubeNormal z‖ = 1 := by
  rw [tubeNormal,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem tubeSlope {z : R3} (hz : z ≠ 0) (u : R3) :
    HasDerivAt (fun r : ℝ => ‖z + r • u‖) (inner ℝ (tubeNormal z) u) 0 := by
  have hl : HasDerivAt (fun r : ℝ => z + r • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z
  have hh := (hl.inner ℝ hl).sqrt (by simp [real_inner_self_eq_norm_sq,hz])
  simp only [zero_smul,add_zero,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),
    real_inner_comm z u] at hh
  convert hh using 1
  rw [tubeNormal,real_inner_smul_left]
  field_simp
  ring

theorem tubeDiff (a v : R3) (d : ℝ) {z : R3} (hz : z ≠ 0) :
    DifferentiableAt ℝ (tubePoint a v d) z := by
  have hn : DifferentiableAt ℝ (fun x : R3 => ‖x‖) z := differentiableAt_id.norm ℝ hz
  have hh := hn.inv (norm_ne_zero_iff.mpr hz)
  unfold tubePoint tubeNormal
  exact ((differentiableAt_const _).add (hn.smul (differentiableAt_const _))).sub
    ((differentiableAt_const d).smul (hh.smul differentiableAt_id))
end
end P23081
