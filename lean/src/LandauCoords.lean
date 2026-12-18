import LandauForm
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma coord_inner (x y : Vel d) :
    ∑ i, x i * y i = ⟪x,y⟫ := by
  rw [real_inner_comm,PiLp.inner_apply]
  simp [RCLike.inner_apply]

lemma coord_sq (k : Dir d) : ∑ i, k.val i ^ 2 = 1 := by
  simp only [sq,coord_inner,dir_self]

lemma coord_CS (k : Dir d) (a : Fin d → ℝ) :
    (∑ i, k.val i * a i)^2 ≤ ∑ i, a i ^ 2 := by
  simpa only [coord_sq,one_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun i => k.val i) a

lemma coords_sum (x : Vel d) :
    ∑ i, x i • unitCoord i = x := by
  ext j
  have he (y : Vel d) : ⟪unitCoord j,y⟫ = y j := by
    simp [unitCoord,EuclideanSpace.inner_single_left]
  rw [← he (∑ i, x i • unitCoord i),inner_sum]
  simp [unitCoord,EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply]

lemma relCoord_sum (x : Vel d) :
    ∑ i, x i • relCoord i = (x,-x) := by
  apply Prod.ext
  · simp [relCoord,Prod.fst_sum,coords_sum]
  · simp [relCoord,Prod.snd_sum,Finset.sum_neg_distrib,coords_sum]

lemma eval_relCoord (x : Vel d) (A : Phase d →L[ℝ] ℝ) :
    ∑ i, x i * A (relCoord i) = A (x,-x) := by
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg A (relCoord_sum x)

lemma perpendicular_CS (x y : Dir d) (a : Fin d → Fin d → ℝ) :
    (∑ i, x.val i * ∑ j, y.val j * a i j)^2 ≤ ∑ i, ∑ j, a i j^2 :=
  (coord_CS x _).trans (Finset.sum_le_sum fun i _ => coord_CS y (a i))

end P23081.V3

