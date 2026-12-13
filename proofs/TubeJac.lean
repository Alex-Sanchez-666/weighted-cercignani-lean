import TubeSlope
open MeasureTheory Real Set Filter
namespace P23081

theorem tubeLinear (a v : R3) (d : ℝ) {z : R3} (hz : z ≠ 0) (u : R3) :
    fderiv ℝ (tubePoint a v d) z u = (-(d/‖z‖)) • u +
      inner ℝ (tubeNormal z) u • (v + (d/‖z‖) • tubeNormal z) := by
  have hl : HasDerivAt (fun r : ℝ => z + r • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z
  have hf : HasFDerivAt (tubePoint a v d) (fderiv ℝ (tubePoint a v d) z) ((fun r : ℝ => z + r • u) 0) := by
    simpa using (tubeDiff a v d hz).hasFDerivAt
  have hn := tubeSlope hz u
  have hi := hn.inv (by simp [hz])
  have hh := ((hn.smul_const v).const_add a).fun_sub ((hi.fun_smul hl).const_smul d)
  have hc : HasDerivAt (fun r : ℝ => tubePoint a v d (z+r • u)) (fderiv ℝ (tubePoint a v d) z u) 0 := by
    exact hf.comp_hasDerivAt 0 hl
  rw [hc.unique hh]
  simp only [Pi.inv_apply,zero_smul,add_zero,tubeNormal,div_eq_mul_inv]
  module

theorem tubeJacobian (a v : R3) (d : ℝ) {z : R3} (hz : z ≠ 0) :
    (fderiv ℝ (tubePoint a v d) z).det = (d/‖z‖)^2 * inner ℝ v (tubeNormal z) := by
  rw [tubeRankDet _ _ _ _ (tubeLinear a v d hz),inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,tubeUnit hz,real_inner_comm v]
  ring
end P23081
