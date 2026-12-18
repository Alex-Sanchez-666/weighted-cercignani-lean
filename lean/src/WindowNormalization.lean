import LocalCloudMoments
open MeasureTheory Real Filter Topology
open scoped SchwartzMap
namespace P23081
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem GasProfile.absolute (hp : GasProfile h) (e : ℝ) :
    AbsoluteMoments (fun v => M v*perturb h e v) ∧
    PhysicalIntegrable (fun v => M v*perturb h e v) := by
  have hi := schwartzPhysical (schwartzDensity hp.smooth hp.compact e)
  rw [funext (schwartzDensityApply hp.smooth hp.compact e)] at hi
  refine ⟨(fixedIffAbsolute hi).mp ?_,hi⟩
  have hd (v : R3) : M v*perturb h e v-M v = e*(M v*h v) := by unfold perturb; ring
  unfold FixedMoments
  simp_rw [hd,mul_smul]
  constructor
  · rw [integral_const_mul,hp.mass,mul_zero]
  constructor
  · have hm := hp.momentumZero
    simp_rw [mul_smul] at hm
    rw [integral_smul,hm,smul_zero]
  simp_rw [mul_assoc]
  have hk := hp.kinetic
  simp_rw [mul_assoc] at hk
  rw [integral_const_mul,hk,mul_zero]

theorem CloudWindow.localAbsolute (hw : CloudWindow h T e A B f) (hp : GasProfile h) (x : R3) :
    LocalCloudMoments x (f 0 x) := by
  have he : f 0 x = fun v => M x*(M v*perturb h e v) := by
    funext v
    rw [hw.atZero]
    rw [mul_assoc]
  rw [he]
  exact rescaleMoments (hp.absolute e).2 (hp.absolute e).1 x
end P23081
