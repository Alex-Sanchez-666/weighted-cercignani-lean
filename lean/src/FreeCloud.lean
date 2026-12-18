import GasProfile
open MeasureTheory Real Set
namespace P23081

abbrev GasState := R3 × R3
abbrev GasField := ℝ → R3 → R3 → ℝ

noncomputable def cloudY (t : ℝ) (x v : R3) := ‖x-t • v‖^2 + ‖v‖^2
noncomputable def freeCloud (t : ℝ) (x v : R3) := M (x-t • v)*M v
noncomputable def cloudConst := (√(2/π)/(4*π))^2
noncomputable def back (t s : ℝ) (x v : R3) := x - (t-s) • v
noncomputable def decay (t : ℝ) := 3/8-t

theorem cloudConstPos : 0 < cloudConst := by unfold cloudConst; positivity

theorem freePositive (t : ℝ) (x v : R3) : 0 < freeCloud t x v := mul_pos (Mpos _) (Mpos _)

theorem cloudFormula (t : ℝ) (x v : R3) :
    freeCloud t x v = cloudConst * exp (-(cloudY t x v)/2) := by
  unfold freeCloud M gaussian cloudConst cloudY
  rw [mul_mul_mul_comm,← exp_add]
  ring_nf

theorem cloudBack (t s : ℝ) (x v : R3) :
    back t s x v - s • v = x - t • v := by
  rw [back,sub_smul]; abel

theorem cloudTravel (t s : ℝ) (x v : R3) :
    cloudY s (back t s x v) v = cloudY t x v ∧
    freeCloud s (back t s x v) v = freeCloud t x v := by
  simp [cloudY,freeCloud,cloudBack]

theorem freeAlong (t : ℝ) (x v : R3) :
    HasDerivAt (fun s => freeCloud s (back t s x v) v) 0 t := by
  simp_rw [fun s => (cloudTravel t s x v).2]
  exact hasDerivAt_const _ _

theorem cloudMarginal (t : ℝ) (v : R3) : (∫ x, freeCloud t x v) = M v := by
  unfold freeCloud
  rw [integral_mul_const,integral_sub_right_eq_self,maxwellMass,one_mul]

theorem cloudPair (t : ℝ) (x v w : R3) :
    cloudY t x v + cloudY t x w =
      2*‖x‖^2 - 2*t*inner ℝ x (v+w) + (1+t^2)*(‖v‖^2+‖w‖^2) := by
  simp only [cloudY,norm_sub_sq_real,real_inner_smul_right,inner_add_right,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem cloudElastic (t : ℝ) (x v w j : R3)
    (he : ‖v+j‖^2 + ‖w-j‖^2 = ‖v‖^2 + ‖w‖^2) :
    cloudY t x (v+j) + cloudY t x (w-j) = cloudY t x v + cloudY t x w := by
  rw [cloudPair,cloudPair,he,show v+j+(w-j) = v+w by abel]

theorem cloudBalance (t : ℝ) (x v w j : R3)
    (he : ‖v+j‖^2 + ‖w-j‖^2 = ‖v‖^2 + ‖w‖^2) :
    freeCloud t x (v+j) * freeCloud t x (w-j) = freeCloud t x v * freeCloud t x w := by
  simp only [cloudFormula]
  rw [mul_mul_mul_comm,mul_mul_mul_comm cloudConst _ cloudConst (exp (-(cloudY t x w)/2)),
    ← exp_add,← exp_add]
  congr 2
  linarith [cloudElastic t x v w j he]
end P23081
