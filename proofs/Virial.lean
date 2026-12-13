import GasBudget
open MeasureTheory Real Set Filter
namespace P23081

theorem virialEnergy (v w n : R3) (hn : ‖n‖ = 1) :
    let a := inner ℝ (v-w) n
    ‖v-a • n‖^2 + ‖w+a • n‖^2 = ‖v‖^2+‖w‖^2 := by
  simp only [norm_sub_sq_real,norm_add_sq_real,real_inner_smul_right,inner_sub_left,
    norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem virialJump {x y : R3} {d : ℝ} (v w n : R3) (hn : ‖n‖ = 1) (hx : x-y=d • n) :
    let a := inner ℝ (v-w) n
    inner ℝ x (v-a • n) + inner ℝ y (w+a • n) -
      (inner ℝ x v + inner ℝ y w) = -d*a := by
  have hu : inner ℝ x n - inner ℝ y n = d := by
    rw [← inner_sub_left,hx,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
    ring
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right]
  linear_combination -inner ℝ (v-w) n * hu

theorem virialY (t : ℝ) (x v : R3) :
    cloudY t x v = ‖x‖^2-2*t*inner ℝ x v+(1+t^2)*‖v‖^2 := by
  simp only [cloudY,norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem virialImpact {x y : R3} {d t : ℝ} (v w n : R3) (hn : ‖n‖ = 1)
    (hx : x-y=d • n) (hd : 0 ≤ d) (ht : 0 ≤ t) (hi : inner ℝ (v-w) n < 0) :
    let a := inner ℝ (v-w) n
    cloudY t x (v-a • n)+cloudY t y (w+a • n) ≤ cloudY t x v+cloudY t y w := by
  have hu := virialJump v w n hn hx
  have he := virialEnergy v w n hn
  dsimp only at hu he ⊢
  simp only [virialY]
  have hg : 0 ≤ -d*inner ℝ (v-w) n := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hd) hi.le
  linarith [mul_nonneg ht (hg.trans_eq hu.symm),congrArg (fun a : ℝ => (1+t^2)*a) he]
end P23081
