import Powers
open Set
namespace P23081

def Relation (a b k A B C D E F : ℝ) : Prop :=
  ∀ x ∈ Ioo a b, A + B*(x-1)^2 + (C+D*(x-1)^2)*x^(k-2) +
    (E+F*(x-1)^2)*x^k = 0

variable {a b k A B C D E F : ℝ}

theorem coeff (ha : 0 < a) (hab : a < b) (h : Relation a b k A B C D E F)
    (f : ℝ → ℝ) :
    (A+B)*f 0 - 2*B*f 1 + B*f 2 + (C+D)*f (k-2) - 2*D*f (k-1) +
    (D+E+F)*f k - 2*F*f (k+1) + F*f (k+2) = 0 := by
  let l : Terms := [(0,A+B),(1,-2*B),(2,B),(k-2,C+D),(k-1,-2*D),
    (k,D+E+F),(k+1,-2*F),(k+2,F)]
  have hl : ∀ x ∈ Ioo a b, ev (fun q => x ^ q) l = 0 := by
    intro x hx
    have hp := ha.trans hx.1
    have h2 : x ^ (2:ℝ) = x^2 := by norm_cast
    simp only [l,ev, Real.rpow_zero, Real.rpow_one,Real.rpow_add hp,h2]
    rw [show k-1 = k-2+1 by ring, Real.rpow_add hp,Real.rpow_one]
    have hu : x^k = x^(k-2)*x^2 := by
      rw [← h2, ← Real.rpow_add hp,sub_add_cancel]
    have hz := h x hx
    rw [hu] at hz ⊢
    linear_combination hz
  have ht := transfer a b ha hab l hl f
  simp only [l,ev] at ht
  linear_combination ht

theorem slope (ha : 0 < a) (hab : a < b) (h : Relation a b k A B C D E F) :
    (k-2)*C + k*E = 0 := by
  linear_combination coeff ha hab h (fun t => t)

theorem powcor (ha : 0 < a) (hab : a < b) (q : ℝ) (hq : q ≠ 0) :
    ¬ ∃ α β δ : ℝ, ∀ x ∈ Ioo a b, (1-δ*(x-1)^2)*x^q = α + β*(x-1)^2 := by
  rintro ⟨α,β,δ,h⟩
  apply hq
  have hr : Relation a b q (-α) (-β) 0 0 1 (-δ) := by
    intro x hx
    linear_combination h x hx
  simpa using slope ha hab hr

end P23081
