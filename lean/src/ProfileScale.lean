import RadialProfile
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def wt (P : ℝ → ℝ) (s : ℝ) := ENNReal.ofReal (P (max 1 s))
def capWt (P : ℝ → ℝ) (n : ℝ≥0∞) (s : ℝ) := min (wt P s) n
def bandWt (P : ℝ → ℝ) (n : ℝ≥0∞) (L : ℝ) :=
  (Ici (4*L)).indicator (capWt P n)

variable {P : ℝ → ℝ} {x y r R : ℝ}
theorem Profile.wt_meas (h : Profile P) : Measurable (wt P) := by
  unfold wt; have := h.meas; fun_prop
theorem Profile.cap_meas (h : Profile P) (n : ℝ≥0∞) : Measurable (capWt P n) :=
  h.wt_meas.min measurable_const
theorem Profile.band_meas (h : Profile P) (n : ℝ≥0∞) (L : ℝ) :
    Measurable (bandWt P n L) := (h.cap_meas n).indicator measurableSet_Ici
theorem Profile.wt_pos (h : Profile P) (x : ℝ) : 0 < wt P x :=
  ENNReal.ofReal_pos.mpr (h.pos _ (le_max_left _ _))
theorem wt_fin (P : ℝ → ℝ) (x : ℝ) : wt P x ≠ ⊤ := ENNReal.ofReal_ne_top

lemma trunc_le {a b C : ℝ≥0∞} (hab : a ≤ C*b) (hC : 1 ≤ C) (n : ℝ≥0∞) :
    min a n ≤ C * min b n := by
  rcases le_total b n with hh|hh
  · rw [min_eq_left hh]; exact (min_le_left _ _).trans hab
  · rw [min_eq_right hh]; exact (min_le_right _ _).trans (le_mul_of_one_le_left' hC)

theorem Profile.close (h : Profile P) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C ≠ ⊤ ∧ ∀ n x y, 1 ≤ x → 1 ≤ y → x ≤ 4*y → y ≤ 4*x →
      capWt P n x ≤ C * capWt P n y := by
  obtain ⟨c,hc,hh⟩ := h.comp
  have hc' : (1:ℝ≥0∞) ≤ ENNReal.ofReal (c^2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  refine ⟨_,hc',ENNReal.ofReal_ne_top,?_⟩
  intro n x y hx hy hxy hyx
  apply trunc_le _ hc'
  rw [wt,wt,max_eq_right hx,max_eq_right hy,← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hh.pow hc 2 hx hy (by linarith) (by linarith))

def gaussCoeff (N : ℕ) : ℝ := 64^N * (N.factorial : ℝ)
def residual (N : ℕ) (R : ℝ) (v : Vel d) :=
  ENNReal.ofReal (gaussCoeff N * exp (-(R^2)/512) * exp (-(1/8)*‖v‖^2))

@[fun_prop] lemma residual_meas (N : ℕ) (R : ℝ) : Measurable (residual (d:=d) N R) := by
  unfold residual; fun_prop

lemma crush_power (N : ℕ) (hx : 1 ≤ x) (hR : 0 ≤ R) (h : R/8 ≤ x) :
    (16*x)^N * exp (-(x^2)/2) ≤
      gaussCoeff N * exp (-(R^2)/512) * exp (-(1/8)*x^2) := by
  have hp : (16*x)^N ≤ gaussCoeff N * exp (x^2/4) := by
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ 16*x)
      (by nlinarith : 16*x ≤ 64*(x^2/4)) N).trans ?_
    rw [mul_pow,gaussCoeff,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (N.factorial:ℝ))).mp
      (pow_div_factorial_le_exp _ (by positivity) _)
  refine (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans ?_
  rw [mul_assoc,mul_assoc (gaussCoeff N) (exp (-(R^2)/512)),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold gaussCoeff; positivity)
  rw [Real.exp_le_exp]
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

end P23081.V3

