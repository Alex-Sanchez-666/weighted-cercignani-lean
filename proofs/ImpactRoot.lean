import FirstSingularNull
open MeasureTheory Real Set Filter
namespace P23081
noncomputable section
variable {N : ℕ} {d t : ℝ} {x v w : Fin N → R3} {i j : Fin N} {n : R3}

def intercept (t : ℝ) (x v : Fin N → R3) : GasTuple N :=
  fun k => (x k-t • v k,v k)

def exitRoot (d : ℝ) (i j : Fin N) (z : GasTuple N) :=
  (-qb i j z + √(grazingEq d i j z))/(2*qa i j z)

def transverse (d : ℝ) (i j : Fin N) (z : GasTuple N) :=
  qa i j z ≠ 0 ∧ grazingEq d i j z ≠ 0

theorem exitFormula {z : GasTuple N} (he : d = ‖sepX i j z+t • sepV i j z‖)
    (hp : 0 < inner ℝ (sepV i j z) (sepX i j z+t • sepV i j z)) :
    transverse d i j z ∧ exitRoot d i j z = t := by
  have ha : qa i j z ≠ 0 := by
    have hn : sepV i j z ≠ 0 := by intro hn; simp [hn] at hp
    rw [qa,real_inner_self_eq_norm_sq]; positivity
  have hb : 0 < qb i j z + 2*qa i j z*t := by
    rw [inner_add_right,real_inner_smul_right] at hp
    unfold qb qa; linarith
  have hc : grazingEq d i j z = (qb i j z + 2*qa i j z*t)^2 := by
    unfold grazingEq
    linear_combination -4 * qa i j z * contactQuadratic i j z he
  refine ⟨⟨ha,by rw [hc]; positivity⟩,?_⟩
  rw [exitRoot,hc,Real.sqrt_sq hb.le]
  field_simp
  ring

theorem interceptSep (x w : Fin N → R3) (t : ℝ) (i j : Fin N) :
    sepX i j (intercept t x w) + t • sepV i j (intercept t x w) = x i-x j := by
  simp only [intercept,sepX,sepV]; module

theorem BinaryHit.exit (h : BinaryHit d x v w i j n) (hd : 0 < d) (t : ℝ) :
    transverse d i j (intercept t x w) ∧ exitRoot d i j (intercept t x w) = t := by
  apply exitFormula
  · rw [interceptSep,h.2.2.1,norm_smul,Real.norm_eq_abs,abs_of_pos hd,h.2.1,mul_one]
  rw [interceptSep,h.2.2.1,real_inner_smul_right]
  exact mul_pos hd (h.reflection.symm ▸ neg_pos.mpr h.2.2.2.1)

def exitNormal (d : ℝ) (i j : Fin N) (z : GasTuple N) :=
  d⁻¹ • (sepX i j z + exitRoot d i j z • sepV i j z)

def undoHit (d : ℝ) (i j : Fin N) (z : GasTuple N) : GasTuple N :=
  let w := bounce (fun k => (z k).2) i j (exitNormal d i j z)
  fun k => ((z k).1 + exitRoot d i j z • ((z k).2-w k),w k)

theorem BinaryHit.undo (h : BinaryHit d x v w i j n) (hd : 0 < d) (t : ℝ) :
    undoHit d i j (intercept t x w) = intercept t x v := by
  have hn : exitNormal d i j (intercept t x w) = n := by
    rw [exitNormal,(h.exit hd t).2,interceptSep,h.2.2.1,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  have hb : bounce w i j n = v := by
    have hr := h.reflection
    obtain ⟨hij,_,_,_,ha,hb,hc,_⟩ := h
    funext k
    by_cases hi : k = i
    · subst k; rw [bounce,if_pos rfl,kick,hr,ha,kick,neg_smul]; abel
    by_cases hj : k = j
    · subst k; rw [bounce,if_neg hij.symm,if_pos rfl,kick,hr,hb,kick,neg_smul]; abel
    simp [bounce,hi,hj,hc k hi hj]
  unfold undoHit
  rw [hn,(h.exit hd t).2]
  change (fun k => (x k-t • w k + t • (w k-bounce w i j n k),bounce w i j n k)) = _
  rw [hb]
  funext k; apply Prod.ext
  · simp only [intercept]; module
  rfl
end
end P23081
