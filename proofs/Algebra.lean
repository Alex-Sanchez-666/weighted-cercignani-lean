import Profiles
namespace P23081
variable {a b k A B C D E F : ℝ}

theorem algebra (ha : 0 < a) (hab : a < b) (h : Relation a b k A B C D E F)
    (h0 : k ≠ 0) (h1 : k ≠ 1) (h2 : k ≠ 2) (h3 : k ≠ 3) :
    C = 0 ∧ E = 0 := by
  have hd := coeff ha hab h (fun t => if t = k-1 then 1 else 0)
  simp (disch := linarith) only [if_neg,if_true,if_false,show 0 ≠ k-1 by intro he; apply h1; linarith, show 1 ≠ k-1 by intro he; apply h2; linarith, show 2 ≠ k-1 by intro he; apply h3; linarith] at hd
  have d : D = 0 := by linarith
  have hc := coeff ha hab h (fun t => if t = k-2 then 1 else 0)
  have c : C = 0 := by
    by_cases h4 : k = 4
    · subst k
      have hb := coeff ha hab h (fun t => if t = 1 then 1 else 0)
      norm_num at hb hc
      linarith
    · simp (disch := linarith) only [if_neg,if_true,if_false,show 0 ≠ k-2 by intro he; apply h2; linarith, show 1 ≠ k-2 by intro he; apply h3; linarith, show 2 ≠ k-2 by intro he; apply h4; linarith] at hc
      linarith
  have hs := slope ha hab h
  rw [c,mul_zero,zero_add] at hs
  exact ⟨c,(mul_eq_zero.mp hs).resolve_left h0⟩

theorem physical (ha : 0 < a) (hab : a < b) (h : Relation a b k A B C 0 E 0)
    (h0 : k ≠ 0) (h2 : k ≠ 2) : C = 0 ∧ E = 0 := by
  have hs := slope ha hab h
  by_cases h1 : k = 1
  · subst k
    have hc := coeff ha hab h (fun t => if t = -1 then 1 else 0)
    norm_num at hc
    constructor <;> linarith
  by_cases h3 : k = 3
  · subst k
    have he := coeff ha hab h (fun t => if t = 3 then 1 else 0)
    norm_num at he
    constructor <;> linarith
  exact algebra ha hab h h0 h1 h2 h3

theorem exceptional (ha : 0 < a) (hab : a < b) (h : Relation a b k A B C D E F) :
    (k = 0 → C = 0) ∧ (k = 1 → C = E) ∧ (k = 2 → E = 0) ∧ (k = 3 → C = -3*E) := by
  have hs := slope ha hab h
  refine ⟨?_,?_,?_,?_⟩ <;> intro hk <;> subst k <;> linarith

end P23081
