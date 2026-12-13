import CoupledGap
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {y : GasTuple s} {a b : ℝ}
def PositionGap (a : ℝ) (x y : GasTuple s) := SameVel x y ∧ ∀ i, ‖(x i).1 - (y i).1‖ ≤ a

theorem PositionGap.free (hxy : PositionGap a x y) (t r : ℝ) :
    PositionGap a (freeTrack t x r) (freeTrack t y r) := by
  refine ⟨hxy.1,fun i => ?_⟩
  simpa only [freeTrack,back,hxy.1 i,sub_sub_sub_cancel_right] using hxy.2 i

theorem PositionGap.child (hxy : PositionGap a x y) (hd : 0 ≤ d) (i : Fin s) (w : R3)
    (hn : ‖n‖ = 1) : PositionGap (a+d) (attachParticle d x i w n) (attachParticle 0 y i w n) := by
  refine ⟨hxy.1.child d i w n,?_⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    simp only [attachParticle,Fin.cons_zero,zero_smul,sub_zero]
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans (add_le_add (hxy.2 i) (by rw [norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_nonneg hd]))
  | succ j => simpa [attachParticle] using (hxy.2 j).trans (le_add_of_nonneg_right hd)

theorem radialDrop (ha : 0 ≤ a) (hab : a ≤ b) :
    exp (-(a^2)/2) - exp (-(b^2)/2) ≤ 2*(b-a) := by
  by_cases hh : 1 ≤ b-a
  · linarith [exp_le_one_iff.mpr (show -(a^2)/2 ≤ 0 by nlinarith),exp_pos (-(b^2)/2)]
  have hl : a+1 ≤ 2 * exp (a^2/2) := by nlinarith [add_one_le_exp (a^2/2),sq_nonneg (a-1)]
  have hk : exp (-(a^2)/2) * (a+1) ≤ 2 := by
    rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    linarith
  have hu := mul_le_mul_of_nonneg_left (add_one_le_exp ((a^2-b^2)/2)) (exp_pos (-(a^2)/2)).le
  rw [← exp_add,show -(a^2)/2+(a^2-b^2)/2 = -(b^2)/2 by ring] at hu
  have hv : (b^2-a^2)/2 ≤ (a+1)*(b-a) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hv (exp_pos (-(a^2)/2)).le,
    mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hab)]

noncomputable def radialStart (v : R3) := exp (-(‖v‖^2)/2)

theorem radialChange (v w : R3) : |radialStart v-radialStart w| ≤ 2*‖v-w‖ := by
  have hh := abs_norm_sub_norm_le v w
  unfold radialStart
  rcases le_total ‖v‖ ‖w‖ with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith [norm_nonneg v])))]
    linarith [radialDrop (norm_nonneg v) h,(abs_le.mp hh).1]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith [norm_nonneg w])))]
  linarith [radialDrop (norm_nonneg w) h,(abs_le.mp hh).2]
end P23081
