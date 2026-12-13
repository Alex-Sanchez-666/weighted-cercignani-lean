import BranchException
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}

theorem pairBackwardY (hd : 0 ≤ d) (ht : 0 ≤ t) (hn : ‖n‖ = 1) (z v w : R3) :
    let a := backwardKick v w n
    cloudY t z v + cloudY t (z-d • n) w ≤
      cloudY t z (v-a) + cloudY t (z-d • n) (w+a) := by
  dsimp only
  unfold backwardKick
  split
  next h =>
    have hk : inner ℝ (v-kick v w n-(w+kick v w n)) n = -inner ℝ (v-w) n := by
      simp only [kick,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
      ring
    have hh := virialImpact (v-kick v w n) (w+kick v w n) n hn
      (show z-(z-d • n) = d • n by abel) hd ht (hk.trans_lt (neg_neg_of_pos h))
    simp only [hk,neg_smul,sub_neg_eq_add,sub_add_cancel,← sub_eq_add_neg,add_sub_cancel_right] at hh
    simpa only [kick,sub_add_cancel,add_sub_cancel_right] using hh
  simp

theorem freeBackward (hd : 0 ≤ d) (ht : 0 ≤ t) (hn : ‖n‖ = 1) (z v w : R3) :
    let a := backwardKick v w n
    freeCloud t z (v-a) * freeCloud t (z-d • n) (w+a) ≤
      freeCloud t z v * freeCloud t (z-d • n) w := by
  dsimp only
  simp only [cloudFormula]
  rw [mul_mul_mul_comm,mul_mul_mul_comm cloudConst (exp (-cloudY t z v/2)),← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [pairBackwardY hd ht hn z v w]))
    (mul_self_nonneg _)

theorem freeAttach (hd : 0 ≤ d) (ht : 0 ≤ t) (hn : ‖n‖ = 1)
    (x : GasTuple s) (i : Fin s) (w : R3) :
    tupleDensity freeCloud t (attachParticle d x i w n) ≤
      tupleDensity freeCloud t x * freeCloud t ((x i).1-d • n) w := by
  have he : (∏ j ∈ Finset.univ.erase i, gasSection freeCloud t (attachParticle d x i w n j.succ)) =
      otherFactors freeCloud t x i := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [attachParticle,(Finset.mem_erase.mp hj).1]
  rw [tupleDensity,Fin.prod_univ_succ,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),he,
    tupleDensity,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hu : 0 ≤ otherFactors freeCloud t x i :=
    Finset.prod_nonneg fun j _ => (freePositive _ _ _).le
  simp only [attachParticle,Fin.cons_zero,Fin.cons_succ,if_true,gasSection]
  rw [← mul_assoc,mul_comm (freeCloud t ((x i).1-d • n) _),mul_right_comm (freeCloud t (x i).1 (x i).2)]
  exact mul_le_mul_of_nonneg_right (freeBackward hd ht hn _ _ _) hu

theorem freeTuplePath (hd : 0 ≤ d)
    (hy : ParticlePath d r (packSector s y) t (packSector s x)) :
    tupleDensity freeCloud r y ≤ tupleDensity freeCloud t x := by
  have he (a) (z : GasTuple s) : tupleDensity freeCloud a z =
      exp (particleSum (freeLog a) (packSector s z)) :=
    (expRatio (p := gasSection freeCloud a) (fun _ => freePositive _ _ _) z).symm
  rw [he,he,exp_le_exp,freeLogSum,freeLogSum]
  have hc : count (packSector s x) = count (packSector s y) := rfl
  rw [hc]
  linarith [hy.virial hd]
end P23081
