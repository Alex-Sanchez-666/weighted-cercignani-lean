import EntropyIntegral
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def quotientCost (Q : ℝ → ℝ) (s : ℝ) := Q s / s^2

structure Radial (W : ℝ → ℝ)  : Prop extends Profile W where
  positive : ∀ s, 0 ≤ s → 0 < W s
  bounded : ∀ R : ℝ, ∃ C : ℝ, ∀ x, 0 ≤ x → x ≤ R → W x ≤ C

variable {Q W P D : ℝ → ℝ} {γ : ℝ}

lemma Profile.floor_on (h : Profile Q) {R : ℝ} (hR : 1 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ s, 1 ≤ s → s ≤ R → c ≤ quotientCost Q s := by
  obtain ⟨N,hn⟩ := h.polynomial
  have hr := zero_lt_one.trans_le hR
  have hp := h.pos 1 le_rfl
  refine ⟨Q 1 / ((2*R)^N * R^2),by positivity,?_⟩
  intro s hs hu
  have hx := zero_lt_one.trans_le hs
  have h₁ : 1/s ≤ s := by rw [div_le_iff₀ hx]; nlinarith
  have hh := hn 1 s le_rfl hs
  rw [div_one,max_eq_right h₁] at hh
  rw [quotientCost,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((2*s)^N * Q s) * s^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = Q s * ((2*s)^N * s^2) := by ring
    _ ≤ _ := by have := h.pos _ hs; gcongr

theorem Radial.global (hw : Radial W) (hq : Profile Q)
    (hb : Below W (quotientCost Q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, 0 ≤ x → W x ≤ C * quotientCost Q (max 1 x) := by
  obtain ⟨k,hk,hu⟩ := hb
  obtain ⟨R,hr⟩ := eventually_atTop.1 (hu.and (eventually_ge_atTop (1:ℝ)))
  have hR := (hr R le_rfl).2
  obtain ⟨c,hc,hc'⟩ := hq.floor_on hR
  obtain ⟨u,hs⟩ := hw.bounded R
  have hp := (hw.positive 1 zero_le_one).trans_le (hs 1 zero_le_one hR)
  refine ⟨max k (u/c),lt_max_of_lt_left hk,?_⟩
  intro x hx
  rcases le_total x R with h|h
  · refine (hs _ hx h).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (hc' _ (le_max_left _ _) (max_le hR h)) (by positivity)))
    exact (div_le_iff₀ hc).mp (le_max_right _ _)
  rw [max_eq_right (hR.trans h)]
  exact (hr x h).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (div_nonneg (hq.pos _ (hR.trans h)).le (sq_nonneg _)))

end P23081.V3

