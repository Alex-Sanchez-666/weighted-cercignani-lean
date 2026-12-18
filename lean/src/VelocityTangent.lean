import ContactTangent
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {N : ℕ} {d : ℝ} {i j : Fin N} {z u : GasTuple N}

theorem fixedNormal (hd : 0 < d) (h : transverse d i j z) (hg : 0 < grazingEq d i j z)
    (hu : atTime (exitRoot d i j z) u = 0) :
    HasDerivAt (fun r => exitNormal d i j (lineAt z u r)) 0 0 := by
  have he := rootSlopeEq h hg u
  rw [hu,Pi.zero_apply,Pi.zero_apply,sub_zero,inner_zero_left,neg_zero] at he
  have ht := (mul_eq_zero.mp he).resolve_right (exitSpeed hd h hg).ne'
  have hs : hitSlope d i j z u = 0 := by simp [hitSlope,hu,ht]
  have hh := (hitVectorDeriv h u).const_smul d⁻¹
  rw [hs,smul_zero] at hh
  exact hh

theorem reflectedVel (hd : 0 < d) (h : transverse d i j z) (hg : 0 < grazingEq d i j z)
    (hu : atTime (exitRoot d i j z) u = 0) :
    (fun k => (fderiv ℝ (undoHit d i j) z u k).2) =
      bounce (fun k => (u k).2) i j (exitNormal d i j z) := by
  have hn := fixedNormal hd h hg hu
  have hk := ((((lineV z u i).fun_sub (lineV z u j)).inner ℝ hn).fun_smul hn)
  simp only [lineZero,inner_zero_right,zero_add,smul_zero] at hk
  funext k
  have hv : HasDerivAt (fun r => (undoHit d i j (lineAt z u r) k).2)
      (fderiv ℝ (undoHit d i j) z u k).2 0 :=
    (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_pi.mp (lineSlope (undoDiff h) u) k)
  apply hv.unique
  by_cases hi : k = i
  · subst k
    simp only [undoHit,bounce,if_true]
    exact (lineV z u i).fun_sub hk
  by_cases hj : k = j
  · simp only [undoHit,bounce,if_neg hi,if_pos hj]
    exact (lineV z u j).fun_add hk
  simp only [undoHit,bounce,if_neg hi,if_neg hj]
  exact lineV z u k

theorem bounceTwice (hij : i ≠ j) (v : Fin N → R3) {n : R3} (hn : ‖n‖ = 1) :
    bounce (bounce v i j n) i j n = v := by
  have he : kick (bounce v i j n i) (bounce v i j n j) n = -kick (v i) (v j) n := by
    simp only [bounce,if_true,if_neg hij.symm,kick]
    rw [← neg_smul]
    congr 1
    rw [inner_sub_left,inner_sub_left,inner_add_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hn,inner_sub_left]; ring
  funext k
  rw [bounce,he]
  by_cases hi : k = i
  · subst k; simp [bounce]
  by_cases hj : k = j
  · subst k; simp [bounce,hi]
  simp [bounce,hi,hj]

theorem undoJacobian (hd : 0 < d) (hij : i ≠ j) (h : transverse d i j z)
    (hg : 0 < grazingEq d i j z) : |(fderiv ℝ (undoHit d i j) z).det| = 1 := by
  let t := exitRoot d i j z
  let D := fderiv ℝ (undoHit d i j) z
  have hn := exitUnit hd h hg
  have he (u : GasTuple N) : atTime t (D (D u)) = atTime t u := by
    unfold t D
    rw [reflectedPos hij h hg,reflectedPos hij h hg,bounceTwice hij _ hn]
  apply squareShear t _ he
  intro u hu
  have hz : atTime t (D u) = 0 := by
    rw [show atTime t (D u) = _ from reflectedPos hij h hg u,hu]
    funext k
    simp [bounce,kick]
  have hv : (fun k => (D (D u) k).2) = fun k => (u k).2 := by
    rw [reflectedVel hd h hg hz,reflectedVel hd h hg hu,bounceTwice hij _ hn]
  funext k
  have hx := congrFun (he u) k
  have hw : (D (D u) k).2 = (u k).2 := congrFun hv k
  unfold atTime at hx
  rw [hw] at hx
  exact Prod.ext (add_right_cancel hx) hw
end P23081
