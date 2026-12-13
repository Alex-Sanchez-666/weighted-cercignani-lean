import TubeJac
open MeasureTheory Real Set Filter
namespace P23081
variable {d : ℝ} {a v z w : R3}

def tubeSide (v : R3) (b : Bool) : Set R3 :=
  {z | z ≠ 0 ∧ (if b then 0 < inner ℝ v (tubeNormal z) else inner ℝ v (tubeNormal z) < 0)}

theorem tubeInjective (a v : R3) (hd : 0 < d) (b : Bool) :
    InjOn (tubePoint a v d) (tubeSide v b) := by
  rintro z ⟨hz,hs⟩ w ⟨hw,ht⟩ he
  have hn : inner ℝ v (tubeNormal z + tubeNormal w) ≠ 0 := by
    rw [inner_add_right]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hs ht <;> linarith
  have hk : (‖z‖-‖w‖) • v = d • (tubeNormal z - tubeNormal w) := by
    unfold tubePoint at he
    rw [sub_smul,smul_sub]
    calc
      _ = (a + ‖z‖ • v - d • tubeNormal z) - (a + ‖w‖ • v - d • tubeNormal w) + (d • tubeNormal z - d • tubeNormal w) := by abel
      _ = _ := by rw [he,sub_self,zero_add]
  have hh := congrArg (fun u : R3 => inner ℝ u (tubeNormal z + tubeNormal w)) hk
  simp only [real_inner_smul_left,inner_sub_left] at hh
  rw [inner_add_right (tubeNormal z),inner_add_right (tubeNormal w),real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,tubeUnit hz,tubeUnit hw,real_inner_comm (tubeNormal z) (tubeNormal w),
    add_comm (1^2 : ℝ),sub_self,mul_zero] at hh
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn)
  rw [hr,sub_self,zero_smul] at hk
  have hu := sub_eq_zero.mp ((smul_eq_zero.mp hk.symm).resolve_left hd.ne')
  have hu' := congrArg (fun n : R3 => ‖w‖ • n) hu
  simpa only [tubeNormal,hr,smul_inv_smul₀ (norm_ne_zero_iff.mpr hw)] using hu'
end P23081
