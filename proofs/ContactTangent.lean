import TangentLine
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {N : ℕ} {d : ℝ} {i j : Fin N} {z : GasTuple N}

theorem exitUnit (hd : 0 < d) (h : transverse d i j z) (hg : 0 < grazingEq d i j z) :
    ‖exitNormal d i j z‖ = 1 := by
  have he := hitVectorSq h.1 hg.le
  rw [real_inner_self_eq_norm_sq] at he
  have hh : ‖hitVector d i j z‖ = d := by nlinarith [norm_nonneg (hitVector d i j z)]
  change ‖d⁻¹ • hitVector d i j z‖ = 1
  rw [norm_smul,hh,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_cancel₀ hd.ne']

theorem exitSpeed (hd : 0 < d) (h : transverse d i j z) (hg : 0 < grazingEq d i j z) :
    0 < inner ℝ (sepV i j z) (exitNormal d i j z) := by
  rw [exitNormal,real_inner_smul_right,inner_add_right,real_inner_smul_right]
  apply mul_pos (inv_pos.mpr hd)
  have he : exitRoot d i j z * (2*qa i j z) = -qb i j z + √(grazingEq d i j z) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h.1)
  unfold qa qb at he
  linarith [Real.sqrt_pos.mpr hg]

theorem rootSlopeEq (h : transverse d i j z) (hg : 0 < grazingEq d i j z)
    (u : GasTuple N) :
    fderiv ℝ (exitRoot d i j) z u * inner ℝ (sepV i j z) (exitNormal d i j z) =
      -inner ℝ (atTime (exitRoot d i j z) u i-atTime (exitRoot d i j z) u j) (exitNormal d i j z) := by
  have he : inner ℝ (hitSlope d i j z u) (exitNormal d i j z) = 0 := by
    change inner ℝ _ (d⁻¹ • hitVector d i j z) = 0
    rw [real_inner_smul_right,hitSlopeOrthogonal h hg, mul_zero]
  rw [hitSlope,inner_add_left,real_inner_smul_left] at he
  linarith

theorem undoPosEq (h : transverse d i j z) (u : GasTuple N) (k : Fin N) :
    atTime (exitRoot d i j z) (fderiv ℝ (undoHit d i j) z u) k =
    atTime (exitRoot d i j z) u k + fderiv ℝ (exitRoot d i j) z u •
      ((z k).2-(undoHit d i j z k).2) := by
  let D := fderiv ℝ (undoHit d i j) z u
  have hD := hasDerivAt_pi.mp (lineSlope (undoDiff h) u) k
  have hx : HasDerivAt (fun r => (undoHit d i j (lineAt z u r) k).1) (D k).1 0 :=
    (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt _ hD
  have hv : HasDerivAt (fun r => (undoHit d i j (lineAt z u r) k).2) (D k).2 0 :=
    (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt _ hD
  have he := hx.unique ((lineX z u k).fun_add ((lineSlope (rootDiff h) u).fun_smul
    ((lineV z u k).fun_sub hv)))
  simp only [lineZero] at he
  change (D k).1 + _ • (D k).2 = _
  rw [he,atTime]; simp only [undoHit]; module

theorem reflectedPos (hij : i ≠ j) (h : transverse d i j z) (hg : 0 < grazingEq d i j z)
    (u : GasTuple N) :
    atTime (exitRoot d i j z) (fderiv ℝ (undoHit d i j) z u) =
    bounce (atTime (exitRoot d i j z) u) i j (exitNormal d i j z) := by
  funext k
  rw [undoPosEq h]
  have he := rootSlopeEq h hg u
  unfold sepV at he
  by_cases hi : k = i
  · subst k
    simp only [undoHit,bounce,if_true,kick,sub_sub_cancel,smul_smul,he,neg_smul]; abel
  by_cases hj : k = j
  · subst k
    simp only [undoHit,bounce,if_neg hij.symm,if_true,kick,sub_add_cancel_left,smul_neg,
      smul_smul,he,neg_smul,neg_neg]
  simp [undoHit,bounce,hi,hj]
end P23081
