import Latitude
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d : ℝ} {x : GasTuple s}

def cleanNormal (d : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3) :=
  ‖n‖ = 1 ∧ inner ℝ ((x i).2-w) n ≠ 0 ∧
    ∀ j, i ≠ j → ‖(x i).1-d • n-(x j).1‖ ≠ d

theorem cleanNormalAE (hd : 0 < d) (hx : x ∈ permitted d s) (i : Fin s) :
    ∀ᵐ w : R3, ∀ᵐ n ∂surface, cleanNormal d x i w n := by
  have hh : ∀ᵐ n ∂surface, ∀ j, i ≠ j → ‖(x i).1-d • n-(x j).1‖ ≠ d := by
    apply ae_all_iff.mpr
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hij => False.elim (hij he)
    exact (secondContactNull (a := (x i).1) (b := (x j).1) hd (hx i j he)).mono fun _ h _ => h
  filter_upwards [show ∀ᵐ w : R3, w ≠ (x i).2 by simp [ae_iff]] with w hw
  filter_upwards [surfaceUnit,equatorNull (sub_ne_zero.mpr hw.symm),hh] with n hn ha hb
  exact ⟨hn,ha,hb⟩

theorem kickIncoming {v w n : R3} (hn : ‖n‖ = 1) (hv : inner ℝ (v-w) n ≠ 0) :
    inner ℝ (v-backwardKick v w n-(w+backwardKick v w n)) n < 0 := by
  unfold backwardKick
  split
  · rename_i h
    simp only [kick,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
    rw [inner_sub_left] at h
    linarith
  · rename_i h
    simpa using lt_of_le_of_ne (not_lt.mp h) hv

theorem attachIncoming (d : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3)
    (hn : cleanNormal d x i w n) :
    let z := attachParticle d x i w n
    (z i.succ).1 - (z 0).1 = d • n ∧ inner ℝ ((z i.succ).2 - (z 0).2) n < 0 := by
  simp only [attachParticle,Fin.cons_succ,Fin.cons_zero,if_true,sub_sub_cancel]
  exact ⟨trivial,kickIncoming hn.1 hn.2.1⟩
end P23081
