import TailAdmissible
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {X : Set (Density d)} {B : Kernel} {W P : ℝ → ℝ} {a R C F k D L E : ℝ}

lemma Controls.real_test (h : Controls X B W) :
    ∃ k : ℝ, 0 < k ∧ ∀ {f : Density d} {x y : ℝ}, f ∈ X → 0 ≤ y →
      ENNReal.ofReal x ≤ entropy W f → diss B f ≤ ENNReal.ofReal y → k*x ≤ y := by
  obtain ⟨c,hc,hc',he⟩ := h
  have hp := ENNReal.toReal_pos hc.ne' hc'
  refine ⟨c.toReal,hp,?_⟩
  intro f x y hf hy hx hd
  apply (ENNReal.ofReal_le_ofReal_iff hy).mp
  rw [ENNReal.ofReal_mul hp.le,ENNReal.ofReal_toReal hc']
  exact (mul_le_mul_of_nonneg_left hx (zero_le c)).trans ((he f hf).trans hd)

lemma flight_center (hd : 2 ≤ d) (hr : 0 ≤ R) : ∃ u : Vel d, ‖u‖ = R := by
  obtain ⟨v⟩ := exists_dir hd
  have hv : ‖v.val‖ = 1 := by simp
  exact ⟨R • v.val,by rw [norm_smul,Real.norm_of_nonneg hr,hv,mul_one]⟩

lemma cancel_shell (ha : 0 < a) (hr : 0 < R) (hk : 0 < k)
    (h : k*(a*R^2*W R) ≤ L * (a*P R)) :
    W R ≤ L/k * quotientCost P R := by
  rw [quotientCost,div_mul_div_comm,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ha
  linarith only [h]

lemma cancel_core (hp : 0 < P R) (hk : 0 < k) (hL : 0 < L)
    (h₁ : R^2*a ≤ E) (h₂ : k ≤ L*(a*P R)) :
    power 2 R ≤ (L*E/k) * P R := by
  rw [power,Real.rpow_two,div_mul_eq_mul_div,le_div_iff₀ hk]
  linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg R),
    mul_le_mul_of_nonneg_right h₁ (mul_pos hL hp).le]

end P23081.V3

