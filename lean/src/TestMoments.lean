import UniformPrices
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure Stats (g : Vel d → ℝ) (m e : ℝ) : Prop where
  meas : Measurable g
  pos : ∀ x, 0 ≤ g x
  int : Integrable g
  mass : ∫ x, g x = m
  eint : Integrable (fun x => ‖x‖^2 * g x)
  energy : ∫ x, ‖x‖^2 * g x = e

variable {g h : Vel d → ℝ} {m e l t c : ℝ}

lemma Stats.finite (h : Stats g m e) : FiniteTwo g :=
  FiniteTwo.of_energy h.int h.eint

lemma Stats.add (hg : Stats g m e) (hh : Stats h l t) : Stats (g+h) (m+l) (e+t) := by
  refine ⟨hg.meas.add hh.meas,fun _ => add_nonneg (hg.pos _) (hh.pos _),
    hg.int.add hh.int,?_,?_,?_⟩
  · simp only [Pi.add_apply]; rw [integral_add hg.int hh.int,hg.mass,hh.mass]
  · simpa only [Pi.add_apply,mul_add] using hg.eint.add hh.eint
  · simp only [Pi.add_apply,mul_add]
    rw [integral_add hg.eint hh.eint,hg.energy,hh.energy]

lemma Stats.scaled (hg : Stats g m e) (hc : 0 ≤ c) : Stats (c • g) (c*m) (c*e) := by
  refine ⟨measurable_const.mul hg.meas,fun _ => mul_nonneg hc (hg.pos _),
    hg.int.const_mul c,?_,?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,hg.mass]
  · simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm c] using hg.eint.const_mul c
  · simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,integral_const_mul,hg.energy]

lemma Stats.momentum (h : Stats g m e) : Integrable (fun x => g x • x) := by
  apply (h.int.add h.eint).mono' (by have := h.meas; fun_prop)
  filter_upwards with x
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h.pos x),Pi.add_apply]
  nlinarith [mul_nonneg (h.pos x) (sq_nonneg (‖x‖-1/2)),h.pos x]

lemma Stats.gas {H₀ : ℝ} (h : Stats g 1 d) (hd : 2 ≤ d) (hc : 0 < H₀)
    (he : ∀ x, g (-x) = g x) (hh : entropy (power 0) g ≤ ENNReal.ofReal H₀) :
    Gas H₀ g := by
  refine ⟨hd,hc,h.meas,h.pos,h.int,h.mass,h.momentum,?_,h.eint,h.energy,hh⟩
  have ht := integral_neg_eq_self (fun x => g x • x) volume
  simp only [he,smul_neg,integral_neg] at ht
  have heq : (2:ℝ) • (∫ x, g x • x) = 0 := by
    rw [two_smul]
    exact (neg_eq_iff_add_eq_zero.mp ht)
  exact (smul_eq_zero.mp heq).resolve_left (by norm_num)

end P23081.V3

