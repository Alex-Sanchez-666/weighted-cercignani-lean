import Sufficient
import Mathlib.Analysis.Calculus.Taylor
open MeasureTheory Real Set Filter Topology Asymptotics
namespace P23081

noncomputable def tilt (z : ℂ) (x : ℝ) := Complex.exp (z * Real.log (1+x))

theorem tiltDeriv (z : ℂ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (tilt z) (tilt z x * z / (↑(1+x:ℝ) : ℂ)) x := by
  have h := ((hasDerivAt_id' x).const_add 1).log (by dsimp; linarith)
  convert (h.ofReal_comp.const_mul z).cexp using 1
  unfold tilt
  push_cast
  ring

theorem tiltSecond (z : ℂ) : iteratedDeriv 2 (tilt z) 0 = z*z-z := by
  have h := ((tiltDeriv z (by norm_num : (-1:ℝ)<0)).mul_const z).div
    (((hasDerivAt_id' (0:ℝ)).const_add 1).ofReal_comp) (by simp)
  have he : deriv (tilt z) =ᶠ[𝓝 (0:ℝ)] (fun x => tilt z x * z) / (fun x => (↑(1+x:ℝ) : ℂ)) := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with x hx
    exact (tiltDeriv z hx).deriv
  rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
  simpa [tilt] using h.deriv

theorem tiltSmooth (z : ℂ) {x : ℝ} (hx : -1 < x) (k : ℕ) :
    ContDiffAt ℝ k (tilt z) x := by
  have h : ContDiffAt ℝ k (fun y : ℝ => Real.log (1+y)) x :=
    (contDiffAt_const.add contDiffAt_id).log (by dsimp; linarith)
  exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x h)).cexp

theorem tiltTaylor (z : ℂ) :
    (fun x : ℝ => tilt z x - (1 + z*x + (z*z-z)/2 * x^2)) =o[𝓝 0] fun x => x^2 := by
  have h0 : (0:ℝ) ∈ Ioi (-1) := by norm_num
  have hc : ContDiffOn ℝ (↑(2:ℕ)) (tilt z) (Ioi (-1)) :=
    fun x hx => (tiltSmooth z hx 2).contDiffWithinAt
  have he := taylor_isLittleO (convex_Ioi _) h0 hc
  rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds h0)] at he
  have ht (x : ℝ) : taylorWithinEval (tilt z) 2 (Ioi (-1)) 0 x =
      1 + z*x + (z*z-z)/2 * x^2 := by
    have hd : deriv (tilt z) 0 = z := by simpa [tilt] using (tiltDeriv z h0).deriv
    rw [taylor_within_apply,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
    simp only [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn
      (tiltSmooth z h0 _) h0,iteratedDeriv_zero,iteratedDeriv_one,hd,tiltSecond]
    norm_num [Nat.factorial,Complex.real_smul,tilt]
    ring
  simpa only [ht,sub_zero] using he
end P23081
