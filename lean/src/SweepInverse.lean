import SweptContact
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d : ℝ} {x : GasTuple s} {i : Fin s} {w n : R3}

theorem restoreKick (v w n : R3) (hn : ‖n‖ = 1)
    (hp : 0 < inner ℝ (v-w) n) :
    kick (v-backwardKick v w n) (w+backwardKick v w n) n = -backwardKick v w n := by
  simp only [backwardKick,if_pos hp]
  simp only [kick,inner_sub_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hn]
  module

theorem restoreVelocity (d : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3) (hn : ‖n‖ = 1) :
    let v := fun k => (attachParticle d x i w n k).2
    ∃ b : Bool, (if b then bounce v i.succ 0 n else v) =
      Fin.cons (α := fun _ => R3) w (fun k => (x k).2) := by
  by_cases hp : 0 < inner ℝ ((x i).2-w) n
  · refine ⟨true,?_⟩
    funext k
    cases k using Fin.cases with
    | zero =>
      simp only [if_true,bounce,if_neg (Fin.succ_ne_zero i).symm,attachParticle,
        Fin.cons_succ,Fin.cons_zero,restoreKick _ _ _ hn hp,add_neg_cancel_right]
    | succ k =>
      by_cases he : k = i
      · subst k
        simp only [if_true,bounce,attachParticle,Fin.cons_succ,Fin.cons_zero,
          restoreKick _ _ _ hn hp,sub_neg_eq_add,sub_add_cancel]
      simp [bounce,attachParticle,he]
  refine ⟨false,?_⟩
  funext k
  cases k using Fin.cases <;> simp [attachParticle,backwardKick,hp]

theorem sweepInverse (hd : 0 < d) (hx : x ∈ permitted d s)
    (hn : cleanNormal d x i w n) (hc : attachParticle d x i w n ∈ closedTuple d (s+1))
    (r : ℝ) :
    let z := sweepRay r (attachParticle d x i w n)
    transverse d i.succ 0 z ∧ ∃ b, sweepDecode d i b z = Fin.cons (α := fun _ => GasState) (r • n,w) x := by
  let a := attachParticle d x i w n
  let z := sweepRay r a
  have hh := (hn.hit hx hc).reverse
  obtain ⟨ht,he⟩ := hh.exit hd r
  have hv : exitNormal d i.succ 0 z = n := by
    unfold z sweepRay
    rw [exitNormal,he,interceptSep,hh.2.2.1,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  obtain ⟨b,hb⟩ := restoreVelocity d x i w n hn.1
  refine ⟨ht,b,?_⟩
  change sweepDecode d i b z = _
  have hr : exitRoot d i.succ 0 z = r := he
  have hu : (fun k => -(z k).2) = fun k => (a k).2 := by funext k; simp [z,sweepRay,intercept]
  simp only [sweepDecode,hr,hv,hu]
  change (if b then bounce (fun k => (a k).2) i.succ 0 n else fun k => (a k).2) = _ at hb
  rw [hb]
  funext k
  cases k using Fin.cases with
  | zero => simp
  | succ k => simp [z,sweepRay,intercept,a,attachParticle]
end P23081
