import PairQuadratic
open MeasureTheory Set Filter
namespace P23081
noncomputable section
variable {N : ℕ} (d : ℝ) (i j a b : Fin N)

def grazingEq (z : GasTuple N) :=
  qb i j z * qb i j z - 4*qa i j z * qc i j d z

def simultaneousEq (z : GasTuple N) :=
  (qa i j z * qc a b d z - qa a b z * qc i j d z) *
  (qa i j z * qc a b d z - qa a b z * qc i j d z) -
  (qa i j z * qb a b z - qa a b z * qb i j z) *
  (qb i j z * qc a b d z - qb a b z * qc i j d z)

theorem grazingRay : RayPoly (grazingEq d i j) :=
  ((rayB i j).mul (rayB i j)).sub (((rayConst 4).mul (rayA i j)).mul (rayC i j d))

theorem simultaneousRay : RayPoly (simultaneousEq d i j a b) := by
  have h := ((rayA i j).mul (rayC a b d)).sub ((rayA a b).mul (rayC i j d))
  exact (h.mul h).sub ((((rayA i j).mul (rayB a b)).sub ((rayA a b).mul (rayB i j))).mul
    (((rayB i j).mul (rayC a b d)).sub ((rayB a b).mul (rayC i j d))))

theorem grazingVanish (z : GasTuple N) (t : ℝ)
    (he : d = ‖sepX i j z+t • sepV i j z‖)
    (ht : inner ℝ (sepV i j z) (sepX i j z+t • sepV i j z) = 0) :
    grazingEq d i j z = 0 := by
  rw [inner_add_right,real_inner_smul_right] at ht
  have hq := contactQuadratic i j z he
  have hb : qb i j z = -2 * t * qa i j z := by unfold qa qb; linarith
  unfold grazingEq
  rw [hb] at hq ⊢
  linear_combination -4 * qa i j z * hq

theorem commonRoot {A B C D E F t : ℝ} (h : A*t^2+B*t+C = 0) (g : D*t^2+E*t+F = 0) :
    (A*F-D*C)*(A*F-D*C) - (A*E-D*B)*(B*F-E*C) = 0 := by
  rw [show C = -(A*t^2+B*t) by linarith,show F = -(D*t^2+E*t) by linarith]
  ring

def launch (k : Fin N) (v : R3) : GasTuple N := fun l => (0,if l = k then v else 0)

theorem grazingAvoid (hd : 0 < d) (hij : i ≠ j) :
    ∀ᵐ z ∂sample volume N, grazingEq d i j z ≠ 0 := by
  obtain ⟨u,hu⟩ := exists_ne (0:R3)
  apply (grazingRay d i j).null (a := launch i u)
  · unfold grazingEq qa qb qc sepV sepX; fun_prop
  simp [grazingEq,qa,qb,qc,sepV,sepX,launch,hij.symm,real_inner_self_eq_norm_sq]
  all_goals simp [hu,hd.ne']

theorem simultaneousAvoid (hd : 0 < d) (hab : a ≠ b)
    (h₁ : ¬ (a = i ∧ b = j)) (h₂ : ¬ (a = j ∧ b = i)) :
    ∀ᵐ z ∂sample volume N, simultaneousEq d i j a b z ≠ 0 := by
  obtain ⟨u,hu⟩ := exists_ne (0:R3)
  have hk : ∃ k, k ≠ i ∧ k ≠ j ∧ (a = k ∨ b = k) := by
    by_cases ha : a = i ∨ a = j
    · exact ⟨b,by grind,by grind,Or.inr rfl⟩
    exact ⟨a,by tauto,by tauto,Or.inl rfl⟩
  obtain ⟨k,hi,hj,hk⟩ := hk
  apply (simultaneousRay d i j a b).null (a := launch k u)
  · unfold simultaneousEq qa qb qc sepV sepX; fun_prop
  rcases hk with rfl | rfl <;>
    simp [simultaneousEq,qa,qb,qc,sepV,sepX,launch,hi.symm,hj.symm,hab,hab.symm,
      real_inner_self_eq_norm_sq] <;> simp [hu,hd.ne']
end
end P23081
