import PickTwo
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ}

def BinaryHit (d : ℝ) (x v w : Fin N → R3) (i j : Fin N) (n : R3) : Prop :=
  i ≠ j ∧ ‖n‖ = 1 ∧ x i - x j = d • n ∧ inner ℝ (v i-v j) n < 0 ∧
  w i = v i-kick (v i) (v j) n ∧ w j = v j+kick (v i) (v j) n ∧
  (∀ k, k ≠ i → k ≠ j → w k = v k) ∧
  ∀ a b, a ≠ b → ¬ (a = i ∧ b = j) → ¬ (a = j ∧ b = i) → d < ‖x a-x b‖

variable {d : ℝ} {x v w : Fin N → R3} {i j : Fin N} {n : R3}

theorem BinaryHit.reflection (h : BinaryHit d x v w i j n) :
    inner ℝ (w i-w j) n = -inner ℝ (v i-v j) n := by
  obtain ⟨_,hn,_,_,ha,hb,_,_⟩ := h
  rw [ha,hb,kick,inner_sub_left,inner_sub_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hn,inner_sub_left]
  ring

theorem BinaryHit.reverse (h : BinaryHit d x v w i j n) :
    BinaryHit d x (-w) (-v) i j n := by
  have he : inner ℝ ((-w) i-(-w) j) n = inner ℝ (v i-v j) n := by
    rw [Pi.neg_apply,Pi.neg_apply,← neg_sub',inner_neg_left,h.reflection,neg_neg]
  obtain ⟨hij,hn,hx,hi,ha,hb,hc,hs⟩ := h
  refine ⟨hij,hn,hx,he.trans_lt hi,?_,?_,?_,hs⟩
  · rw [kick,he,Pi.neg_apply,Pi.neg_apply,ha,kick]; abel
  · rw [kick,he,Pi.neg_apply,Pi.neg_apply,hb,kick]; abel
  intro k hk hl
  simp only [Pi.neg_apply,hc k hk hl]

noncomputable def bounce (v : Fin N → R3) (i j : Fin N) (n : R3) (k : Fin N) :=
  if k = i then v i-kick (v i) (v j) n else
    if k = j then v j+kick (v i) (v j) n else v k

theorem BinaryHit.determined (h : BinaryHit d x v w i j n) : w = bounce v i j n := by
  obtain ⟨hij,_,_,_,ha,hb,hc,_⟩ := h
  funext k
  by_cases hi : k = i
  · subst k; simp [bounce,ha]
  by_cases hj : k = j
  · subst k; simp [bounce,hij.symm,hb]
  simp [bounce,hi,hj,hc k hi hj]
end P23081
