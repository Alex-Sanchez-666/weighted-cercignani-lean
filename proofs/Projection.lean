import Equivalence
open MeasureTheory Real Set Filter Topology
namespace P23081

def Physical (p : R3 → ℝ) : Prop :=
  ∀ a, (∫ x, M x * (p x-1) * mode a x) = 0

theorem scalarProjection {m L t w : ℝ} (hm : 0 < m) (hm' : m < 1) (hL : 1 < L)
    (ht : t ∈ Icc m L) (hw : 0 < w) {A : ℝ} (ha : 0 ≤ A) (u : ℝ) :
    2*m*A*u^2 ≤ 2*A*((t-1)*u) + L^2*A^2*(w*(log t-u)^2) + w⁻¹*u^2 := by
  obtain ⟨c,hc,he⟩ := secant hm (show (1:ℝ) ∈ Icc m L from ⟨hm'.le,hL.le⟩) ht
  rw [log_one,sub_zero] at he
  have h₁ := mul_le_mul_of_nonneg_right hc.1 (show 0 ≤ 2*A*u^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hm.le.trans hc.1) hc.2 2)
    (show 0 ≤ A^2*w*(log t-u)^2 by positivity)
  have h₃ := div_nonneg (sq_nonneg (A*w*c*(log t-u)+u)) hw.le
  have h₄ : 0 ≤ A^2*w*c^2*(log t-u)^2+2*A*c*(log t-u)*u+w⁻¹*u^2 := by
    apply le_trans h₃
    exact le_of_eq (by field_simp; ring)
  rw [he]
  linarith

theorem energyIntCompact {g : R3 → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (t : ℝ) :
    Integrable (fun x => M x * speed x^t * g x ^ 2) := by
  apply Continuous.integrable_of_hasCompactSupport
  · have hu : Continuous (fun x => speed x ^ t) :=
      (show Continuous speed by unfold speed; fun_prop).rpow_const (fun x => Or.inl (speed_pos x).ne')
    exact ((show Continuous M by unfold M gaussian; fun_prop).mul hu).mul (hg.pow 2)
  apply HasCompactSupport.intro hc
  intro x hx
  have hz : g x = 0 := not_ne_iff.mp (fun hn => hx (subset_tsupport _ hn))
  simp [hz]

theorem momentInt {m L : ℝ} {p : R3 → ℝ} (h : RatioClass m L p) (a : Coeff) :
    Integrable (fun x => M x * (p x-1) * mode a x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((show Continuous M by unfold M gaussian; fun_prop).mul
      (h.smooth.continuous.sub continuous_const)).mul (modeCont a)
  apply HasCompactSupport.intro h.compact
  intro x hx
  have hz : p x-1 = 0 := not_ne_iff.mp (fun hn => hx (subset_tsupport _ hn))
  simp [hz]

theorem residualInt {g : R3 → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (t : ℝ) (a : Coeff) :
    Integrable (fun x => M x * speed x ^ t * (g x-mode a x)^2) := by
  apply (((energyIntCompact hg hc t).add (modeInt t a)).const_mul 2).mono'
  · unfold M gaussian speed mode; fun_prop
  filter_upwards with x
  have hp := speed_pos x
  have hm := Mpos x
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    0 ≤ M x * speed x ^ t * (g x-mode a x)^2)]
  linarith [mul_nonneg (by positivity : 0 ≤ M x * speed x ^ t) (sq_nonneg (g x + mode a x))]

theorem projectionIntegral {m L : ℝ} {p : R3 → ℝ} (h : RatioClass m L p) (hphys : Physical p)
    (k : ℝ) {A : ℝ} (ha : 0 ≤ A) (a : Coeff) :
    2*m*A*energy 0 (mode a) ≤ L^2*A^2*energy k (fun x => log (p x)-mode a x) +
      energy (-k) (mode a) := by
  have hi := (momentInt h a).const_mul (2*A)
  have hj := (residualInt h.logSmooth.continuous h.logCompact k a).const_mul (L^2*A^2)
  have hu : (∫ x, 2*m*A*(M x * speed x^(0:ℝ) * mode a x^2)) ≤
      ∫ x, (2*A*(M x*(p x-1)*mode a x) +
        L^2*A^2*(M x*speed x^k*(log (p x)-mode a x)^2)) + M x * speed x^(-k) * mode a x^2 := by
    apply integral_mono ((modeInt 0 a).const_mul _) ((hi.add hj).add (modeInt (-k) a))
    intro x
    simp only [Pi.add_apply,Function.comp_apply,rpow_zero,mul_one,rpow_neg (speed_pos x).le]
    have hs := scalarProjection h.lower h.low h.high (h.bounds x)
      (rpow_pos_of_pos (speed_pos x) k) ha (mode a x)
    linarith [mul_le_mul_of_nonneg_left hs (Mpos x).le]
  simp only [Function.comp_apply] at hj
  have hij := hi.add hj
  simp only [Pi.add_def] at hij
  rw [integral_add hij (modeInt (-k) a),integral_add hi hj,
    integral_const_mul,integral_const_mul,integral_const_mul,hphys a,mul_zero,zero_add] at hu
  exact hu
end P23081
