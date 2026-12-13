import ZeroAngle
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}

noncomputable def otherFactors (f : GasField) (t : ℝ) (x : GasTuple s) (i : Fin s) :=
  ∏ j ∈ Finset.univ.erase i, gasSection f t (x j)

theorem attachZeroProduct (f : GasField) (t : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3) :
    let a := backwardKick (x i).2 w n
    tupleDensity f t (attachParticle 0 x i w n) =
      (f t (x i).1 ((x i).2-a) * f t (x i).1 (w+a)) * otherFactors f t x i := by
  dsimp only
  rw [tupleDensity,Fin.prod_univ_succ,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, gasSection f t (attachParticle 0 x i w n j.succ)) =
      otherFactors f t x i := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [attachParticle,(Finset.mem_erase.mp hj).1]
  rw [he]
  simp only [attachParticle,Fin.cons_zero,Fin.cons_succ,if_true,zero_smul,sub_zero,gasSection]
  ring

theorem CloudWindow.zeroAngle (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x : GasTuple s) (i : Fin s) (w : R3) :
    (∫ n, inner ℝ ((x i).2-w) n * tupleDensity f t (attachParticle 0 x i w n) ∂surface) =
    (∫ a, gasTerm (f t (x i).1) (f t (x i).1) (x i).2 w a ∂angles) * otherFactors f t x i := by
  have hm : Measurable (f t (x i).1) :=
    (hw.mild.sectionMeas t).comp (f := fun v => ((x i).1,v)) (measurable_const.prodMk measurable_id)
  have hh := impactTermEq hm (x i).2 w
  have hi := hh.1.mpr (gasAngleInt hw.mild.control hw.mild.control hw.time.small ht (x i).1 (x i).2 w)
  simp_rw [attachZeroProduct,← mul_assoc (inner ℝ ((x i).2-w) _) (_ * _) (otherFactors f t x i),branchZeroPoint]
  rw [integral_mul_const,integral_add hi ((surfaceLinearInt _).mul_const _),
    integral_mul_const,surfaceLinearZero,zero_mul,add_zero,hh.2]

theorem CloudWindow.zeroBranch (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x : GasTuple s) (i : Fin s) :
    signedBranch 0 (tupleDensity f t) x i =
    gasQ (f t (x i).1) (f t (x i).1) (x i).2 * otherFactors f t x i := by
  unfold signedBranch gasQ
  simp_rw [hw.zeroAngle ht x i,integral_mul_const]
end P23081
