import TangentLoss

open Real
noncomputable section
namespace P23081.Alignment

/-- The two logarithmic remainders in the component estimate of Section 4.5.
The arguments x,y are the full products, a,b are one component before and
after collision. The identity itself does not require x ≥ y or a ≥ b. -/
theorem supportDefectExact {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    let s := x*b/(y*a)
    V3.supporting x y a b - (a-b)*log (a/b) =
      a*(log s-s+1) + b*(log (1/s)-1/s+1) := by
  dsimp only
  have h : log (x*b/(y*a)) = log (x/y) - log (a/b) := by
    rw [show x*b/(y*a) = x/y/(a/b) by field_simp,
      log_div (by positivity) (by positivity)]
  have g : log (1/(x*b/(y*a))) = -(log (x/y) - log (a/b)) := by
    rw [one_div, log_inv, h]
  rw [g, h, V3.supporting]
  field_simp
  ring

/-- In the ordered half of the collision domain, an unchanged component
contributes zero to the upper bound obtained by summing positive parts. -/
theorem invariantPositivePart {x y a : ℝ} (hy : 0 < y) (hxy : y ≤ x) (ha : 0 ≤ a) :
    max (V3.supporting x y a a) 0 = 0 :=
  max_eq_right (V3.supporting_falling hy hxy ha le_rfl)

#print axioms supportDefectExact
#print axioms invariantPositivePart

end P23081.Alignment
