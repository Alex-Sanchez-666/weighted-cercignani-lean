import EvolvePath
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {x v w u : Fin N → R3} {d : ℝ} {i j a b : Fin N} {n m : R3}

theorem BinaryHit.distance (h : BinaryHit d x v w i j n) (hd : 0 < d) : ‖x i-x j‖ = d := by
  rw [h.2.2.1,norm_smul,Real.norm_eq_abs,abs_of_pos hd,h.2.1,mul_one]

theorem BinaryHit.boundary (h : BinaryHit d x v w i j n) (hd : 0 < d) :
    x ∉ allowed d N := fun hx => (hx i j h.1).ne (h.distance hd).symm

theorem BinaryHit.swapPair (h : BinaryHit d x v w i j n) : BinaryHit d x v w j i (-n) := by
  obtain ⟨hij,hn,hx,hi,ha,hb,hc,hs⟩ := h
  have he : inner ℝ (v j-v i) (-n) = inner ℝ (v i-v j) n := by
    rw [← neg_sub (v i) (v j),inner_neg_left,inner_neg_right,neg_neg]
  refine ⟨hij.symm,by rw [norm_neg,hn],?_,he.trans_lt hi,?_,?_,
    fun k hk hl => hc k hl hk,fun _ _ hab h₁ h₂ => hs _ _ hab h₂ h₁⟩
  · rw [← neg_sub (x i) (x j),hx,smul_neg]
  · rw [kick,he,smul_neg,sub_neg_eq_add]; exact hb
  rw [kick,he,smul_neg,← sub_eq_add_neg]; exact ha

theorem BinaryHit.uniquePair (h : BinaryHit d x v w i j n)
    (g : BinaryHit d x v u i j m) (hd : 0 < d) : w = u := by
  have he : n = m := by
    have ht := congrArg (fun y : R3 => d⁻¹ • y) (h.2.2.1.symm.trans g.2.2.1)
    simpa only [smul_smul,inv_mul_cancel₀ hd.ne',one_smul] using ht
  subst m
  exact h.determined.trans g.determined.symm

theorem BinaryHit.uniqueVelocity (h : BinaryHit d x v w i j n)
    (g : BinaryHit d x v u a b m) (hd : 0 < d) : w = u := by
  by_cases h₁ : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := h₁; exact h.uniquePair g hd
  by_cases h₂ : a = j ∧ b = i
  · obtain ⟨rfl,rfl⟩ := h₂; exact h.swapPair.uniquePair g hd
  have hs := h.2.2.2.2.2.2.2 a b g.1 h₁ h₂
  exact False.elim (hs.ne (g.distance hd).symm)
end P23081
