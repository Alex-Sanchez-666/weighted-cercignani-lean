import MomentGrowth
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ}

lemma Profile.ratio_away (h : Profile P) :
    ∃ n : ℕ, ∀ r x y : ℝ, 1 ≤ r → r/4 ≤ x → 0 ≤ y → y ≤ 2*r →
      ENNReal.ofReal (P r) ≤ ENNReal.ofReal ((16*x)^n) * wt P y := by
  obtain ⟨N,hN⟩ := h.polynomial
  refine ⟨N,?_⟩
  intro r x y hr hx hy hy'
  have hx' : 0 < x := by linarith
  have hr' : 0 < r := by linarith
  have ht : 1 ≤ max 1 y := le_max_left _ _
  have he : max (r / max 1 y) (max 1 y / r) ≤ 8*x := by
    apply max_le
    · exact (div_le_self hr'.le ht).trans (by linarith)
    · exact (div_le_self (by positivity : 0 ≤ max 1 y) hr).trans (max_le (by linarith) (by linarith))
  rw [wt,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((hN _ _ hr ht).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) N) (h.pos _ ht).le))

variable {f : Vel d → ℝ} {a η θ x y t c r : ℝ}

lemma small_thermal (v : Vel d) (hc : c ≤ 1/2048) (ht : 0 ≤ t) (hu : t ≤ 64*‖v‖^2) :
    ENNReal.ofReal (surcharge c t) * mm v ≤ broad 0 0 v := by
  refine le_trans ?_ (broaden hc ht 0 v hu)
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  simp only [mm,residual,gaussCoeff,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,
    zero_pow (by norm_num : 2 ≠ 0), neg_zero,zero_div,exp_zero,one_mul]
  exact ENNReal.ofReal_le_ofReal ((maxwell_upper _).trans (exp_le_exp.mpr (by nlinarith)))

def fuel (a η : ℝ) (f : Vel d → ℝ) (v : Vel d) :=
  ENNReal.ofReal (exp (a * ‖v‖^η) * f v)

@[fun_prop] theorem fuel_meas (a η : ℝ) (hf : Measurable f) : Measurable (fuel a η f) := by
  unfold fuel; fun_prop

theorem Profile.transfer_fuel (h : Profile P) (d : ℕ) (ha : 0 < a) (hη : 0 < η) (hu : η ≤ 2) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : Vel d → ℝ, ∀ x : Vel d, ∀ y r t : ℝ,
      1 ≤ r → 1 ≤ ‖x‖ → r/4 ≤ ‖x‖ → 0 ≤ y → y ≤ 2*r → 0 ≤ t → t ≤ r^η →
      ENNReal.ofReal (P r) * ENNReal.ofReal (surcharge (costSlope a) t) * dens f x ≤
      K * (fuel a η f x * wt P y) := by
  obtain ⟨n,hn⟩ := h.ratio_away
  obtain ⟨C,hC,hc⟩ := moment_high ha hη (costSlope_pos ha) (min_le_right _ _) n
  refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,?_⟩
  intro f x y r t hr hx hx' hy hy' ht ht'
  have hi := ENNReal.ofReal_le_ofReal (hc _ _ hx ht
    (ht'.trans (moment_scale hη hu (by linarith : 0 ≤ r) hx')))
  rw [ENNReal.ofReal_mul (by unfold surcharge; positivity),ENNReal.ofReal_mul hC.le] at hi
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hn _ _ _ hr hx' hy hy')
    (zero_le _)) (zero_le _)).trans ?_
  rw [fuel,ENNReal.ofReal_mul (exp_pos _).le,dens]
  convert mul_le_mul_of_nonneg_right hi (zero_le (wt P y * ENNReal.ofReal (f x))) using 1 <;> ring

end P23081.V3

