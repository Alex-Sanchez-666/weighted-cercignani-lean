import CleanBalance
open MeasureTheory Real Set
namespace P23081
variable {N : ℕ} {d : ℝ} {i j : Fin N} {z : GasTuple N}

theorem shiftPosition (r : ℝ) (z : GasTuple N) (i : Fin N) :
    (atImpact r z i).1 = (z i).1 + r • (z i).2 := by simp [atImpact,travel,back]

theorem shiftSep (r : ℝ) (z : GasTuple N) (i j : Fin N) :
    sepX i j (atImpact r z) = sepX i j z + r • sepV i j z := by
  simp only [sepX,sepV,shiftPosition]; module

theorem shiftGrazing (r d : ℝ) (z : GasTuple N) (i j : Fin N) :
    grazingEq d i j (atImpact r z) = grazingEq d i j z := by
  have hv : sepV i j (atImpact r z) = sepV i j z := rfl
  simp only [grazingEq,qa,qb,qc,hv,shiftSep,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (sepV i j z) (sepX i j z)]
  ring

theorem shiftExit (r : ℝ) (h : transverse d i j z) :
    exitRoot d i j (atImpact r z) = exitRoot d i j z - r := by
  have ha : qa i j (atImpact r z) = qa i j z := rfl
  have hv : sepV i j (atImpact r z) = sepV i j z := rfl
  rw [exitRoot,exitRoot,ha,shiftGrazing,qb,qb,shiftSep,hv,inner_add_right,real_inner_smul_right]
  have hh := h.1
  unfold qa at hh ⊢
  field_simp
  <;> ring

theorem shiftUndo (r : ℝ) (h : transverse d i j z) :
    undoHit d i j (atImpact r z) = atImpact r (undoHit d i j z) := by
  have hv : sepV i j (atImpact r z) = sepV i j z := rfl
  have hn : exitNormal d i j (atImpact r z) = exitNormal d i j z := by
    rw [exitNormal,exitNormal,shiftSep,hv,shiftExit r h]
    module
  funext a
  apply Prod.ext
  · rw [shiftPosition]
    simp only [undoHit,hn,shiftExit r h,shiftPosition]
    change (z a).1 + r • (z a).2 + (exitRoot d i j z-r) •
      ((z a).2-bounce (phaseVel z) i j (exitNormal d i j z) a) = _
    unfold phaseVel
    module
  change (undoHit d i j (atImpact r z) a).2 = (undoHit d i j z a).2
  simp only [undoHit,hn]
  rfl
end P23081
