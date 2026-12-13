import CollisionChain
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {N : ℕ} {d T : ℝ} {a b : GasFrame N}

noncomputable def frameEnergy (a : GasFrame N) := ∑ i, ‖a.vel i‖^2
noncomputable def frameVirial (a : GasFrame N) := ∑ i, inner ℝ (a.pos i) (a.vel i)

theorem CollisionStep.energy (h : CollisionStep d a b) : frameEnergy b = frameEnergy a := by
  obtain ⟨_,_,_,i,j,n,hij,hn,_,_,hi,hj,hc,_⟩ := h
  have he : ‖b.vel i‖^2+‖b.vel j‖^2 = ‖a.vel i‖^2+‖a.vel j‖^2 := by
    rw [hi,hj]; exact virialEnergy _ _ _ hn
  exact le_antisymm (twoChanges _ _ i j hij (fun k hk hl => by rw [hc k hk hl]) he.le)
    (twoChanges _ _ i j hij (fun k hk hl => by rw [hc k hk hl]) he.ge)

theorem CollisionStep.impulse (h : CollisionStep d a b) (hd : 0 < d) (k : Fin N) :
    d * dist (a.vel k) (b.vel k) ≤ frameVirial b - frameVirial a := by
  obtain ⟨ht,hs,_,i,j,n,hij,hn,hx,hp,hi,hj,hc,_⟩ := h
  have hv := virialJump (a.vel i) (a.vel j) n hn hx
  dsimp only at hv
  let u := inner ℝ (a.vel i-a.vel j) n
  have hm : dist (a.vel k) (b.vel k) ≤ -u := by
    by_cases hki : k = i
    · subst k; rw [hi,dist_eq_norm,sub_sub_cancel,kick,norm_smul,hn,mul_one,
        Real.norm_eq_abs,abs_of_neg hp]
    by_cases hkj : k = j
    · subst k; rw [hj,dist_eq_norm,sub_add_cancel_left,norm_neg,kick,norm_smul,hn,mul_one,
        Real.norm_eq_abs,abs_of_neg hp]
    rw [hc k hki hkj,dist_self]; exact (neg_pos.mpr hp).le
  let F := fun l => inner ℝ (b.pos l) (a.vel l)
  let G := fun l => inner ℝ (b.pos l) (b.vel l)
  have he : G i+G j - (F i+F j) = -d*u := by unfold G F; rw [hi,hj]; exact hv
  have hl : frameVirial a ≤ ∑ l, F l := by
    apply Finset.sum_le_sum
    intro l _
    unfold F
    rw [hs,drift,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg _))
  have hs' : ∑ l, (F l + (if i = l then -d*u else 0)) ≤ ∑ l, G l := by
    apply twoChanges _ _ i j hij
    · intro l h₁ h₂; simp [G,F,hc l h₁ h₂,h₁.symm]
    simp [hij]; linarith
  rw [Finset.sum_add_distrib] at hs'
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true] at hs'
  change _ ≤ (∑ l, G l) - _
  linarith [mul_le_mul_of_nonneg_left hm hd.le]
end P23081
