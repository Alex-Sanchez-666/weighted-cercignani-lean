import OrthogonalMode
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

variable {k a b q : ℝ} {g : ℝ → ℝ}

variable {u : R3 → ℝ} {p : Coeff}

theorem projectDistance (hu : Continuous u) (hc : HasCompactSupport u) (hp : Projects u p)
    (q : Coeff) (k : ℝ) {C : ℝ} (hC : 0 < C)
    (he : ∀ a : Coeff, energy (-k) (mode a) ≤ C * energy 0 (mode a)) :
    energy 0 (mode (p-q)) ≤ C*energy k (fun x => u x-mode q x) := by
  let a := p-q
  have hi : Integrable (fun x => M x*(u x-mode p x)*mode a x) := by
    simp only [mul_sub,sub_mul]
    exact (compactFinite hu hc a).sub (gramFinite p a)
  have h1 := (modeInt 0 a).const_mul (2*C)
  have h2 := hi.const_mul (2*C)
  have h3 := (residualInt hu hc k q).const_mul (C^2)
  have hh := integral_mono (h1.add h2) (h3.add (modeInt (-k) a)) (by
    intro x
    simp only [Pi.add_apply,rpow_zero,mul_one,rpow_neg (speed_pos x).le]
    have hs := rpow_pos_of_pos (speed_pos x) k
    have hz := mul_nonneg (Mpos x).le (div_nonneg
      (sq_nonneg (C*speed x^k*(u x-mode q x)-mode a x)) hs.le)
    have hx : mode p x = mode a x + mode q x := by rw [← modeSum,show a+q=p by simp [a]]
    rw [hx]
    apply le_of_mul_le_mul_left _ hs
    have hz2 := mul_nonneg (Mpos x).le (sq_nonneg (C*speed x^k*(u x-mode q x)-mode a x))
    rw [mul_add _ (C^2 * _) _,show speed x^k*(M x*(speed x^k)⁻¹*mode a x^2) = M x*mode a x^2 by field_simp]
    linarith)
  simp only [Pi.add_def] at hh
  rw [integral_add h1 h2,integral_add h3 (modeInt (-k) a),
    integral_const_mul,integral_const_mul,integral_const_mul,hp a] at hh
  apply le_of_mul_le_mul_left _ hC
  have hv := he a
  unfold energy at hv ⊢
  change C*(∫ x, M x*speed x^(0:ℝ)*mode a x^2) ≤ _
  linarith
end P23081
