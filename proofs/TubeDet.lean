import SectorSampling
open MeasureTheory Real Set Filter
namespace P23081
theorem tubeRankDet (A : R3 →L[ℝ] R3) (c : ℝ) (n w : R3)
    (ha : ∀ u, A u = c • u + inner ℝ n u • w) :
    A.det = c^2 * (c + inner ℝ n w) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb (x : R3) (i : Fin 3) : b.repr x i = x i := by
    change b.equivFun x i = _
    unfold b
    rw [OrthonormalBasis.coe_toBasis_repr]
    exact EuclideanSpace.basisFun_repr _ _ _ _
  have he (i j : Fin 3) : LinearMap.toMatrix b b A.toLinearMap i j =
      c * (if j = i then 1 else 0) + n j * w i := by
    rw [LinearMap.toMatrix_apply,hb]
    change (A (b j)) i = _
    rw [ha]
    simp [b,EuclideanSpace.single_apply,PiLp.inner_apply,eq_comm]
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix b,Matrix.det_fin_three]
  simp [he,PiLp.inner_apply,Fin.sum_univ_succ]
  ring
end P23081
