import CostBounds
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def SecondBound (d : ℕ) (b : Kernel) :=
  ∃ T : ℝ, 0 < T ∧ ∀ r, 0 < r → (∫ θ, θ^2 ∂beta d (b r)) ≤ T

variable {b q : Kernel} {p : ℝ → ℝ} {r γ η θ : ℝ}

lemma Angular.bounded (h : Angular d p) : SecondBound d (fun _ => p) :=
  ⟨_,h.nonzero,fun _ _ => le_rfl⟩

lemma Charge.kinetic_bound (h : Charge d b q) (a : AngularFamily d b)
    (ha : SecondBound d b) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, 1 ≤ s → quotientCost (rawQ d b q γ) s ≤ C * s^γ := by
  obtain ⟨T,ht,hu⟩ := ha
  refine ⟨T,ht,?_⟩
  intro s hs
  have hx := zero_lt_one.trans_le hs
  have hi := integral_mono (h.int a hx) ((a.each s hx).second.const_mul (s^2))
    (fun _ => h.upper hx)
  rw [integral_const_mul] at hi
  rw [quotientCost,rawQ,div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_left (hu s hx) (sq_nonneg s))) (by positivity))
  exact le_of_eq (by ring)

lemma mild_log (hr : 1 ≤ r) (hθ : θ ∈ front) :
    logCost r θ ≤ (4*r) * unitCost r θ := by
  have hx := zero_lt_one.trans_le hr
  have h := hθ.1
  have ht : θ ≤ 2 := by linarith [hθ.2,pi_le_four]
  unfold unitCost logCost
  rcases le_total (r^2*θ^2) 1 with hp|hp
  · rw [min_eq_right hp]
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+r^2*θ^2)
    exact (by linarith : log (1+r^2*θ^2) ≤ r^2*θ^2).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  rw [min_eq_left hp,mul_one]
  have hn := log_le_log (by positivity : 0 < 1+r^2*θ^2)
    (show 1+r^2*θ^2 ≤ (1+r*θ)^2 by nlinarith [mul_pos hx h])
  rw [log_pow,Nat.cast_ofNat] at hn
  nlinarith [log_le_sub_one_of_pos (by positivity : 0 < 1+r*θ)]

end P23081.V3

