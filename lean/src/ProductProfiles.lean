import GlobalTail
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {μ : Measure ℝ} {b : ℝ → ℝ} {x y : ℝ}

theorem power_close (γ : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (h₁ : x ≤ 2*y) (h₂ : y ≤ 2*x) :
    x^γ ≤ 2^|γ| * y^γ := by
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hq γ),← Real.div_rpow hp.le hq.le]
  rcases le_total 0 γ with h|h
  · rw [abs_of_nonneg h]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hq).mpr h₁) h
  · rw [abs_of_nonpos h,show x/y = (y/x)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hp).mpr h₂) (neg_nonneg.mpr h)

theorem mono_J (hi : Integrable (fun θ : ℝ => θ^2) μ) (hx : 0 ≤ x) (hy : x ≤ y) : J μ x ≤ J μ y := by
  apply integral_mono (intJ hi _) (intJ hi _)
  intro θ
  exact log_le_log (by positivity : 0 < 1 + x^2 * θ^2)
    (add_le_add_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hy 2) (sq_nonneg θ)) _)

theorem Angular.profiles (h : Angular d b) (γ : ℝ) :
    Profile (rawA d (fun _ => b) γ) ∧ Profile (rawK d (fun _ => b) γ) := by
  have hc : 1 ≤ (2:ℝ)^|γ| * 2^2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (abs_nonneg γ)) (by norm_num)
  constructor
  · refine ⟨h.family.rawA_meas γ,fun x hx => (h.family.raw_pos γ (by linarith : 0 < x)).1,
      _,hc,?_⟩
    intro x y hx hy h₁ h₂
    unfold rawA
    rw [mul_mul_mul_comm ((2:ℝ)^|γ|)]
    exact mul_le_mul (power_close γ hx hy h₁ h₂)
      ((mono_H h.second (by linarith : 0 ≤ x) h₁).trans (angular_scale h.second y 2 (by norm_num)).1)
      (positive_cost h.second h.nonzero (by linarith : 0 < x)).1.le
      (by have : 0 < y := (by linarith); positivity)
  · refine ⟨h.family.rawK_meas γ,fun x hx => (h.family.raw_pos γ (by linarith : 0 < x)).2,
      _,hc,?_⟩
    intro x y hx hy h₁ h₂
    unfold rawK
    rw [mul_mul_mul_comm ((2:ℝ)^|γ|)]
    exact mul_le_mul (power_close γ hx hy h₁ h₂)
      ((mono_J h.second (by linarith : 0 ≤ x) h₁).trans (angular_scale h.second y 2 (by norm_num)).2)
      (positive_cost h.second h.nonzero (by linarith : 0 < x)).2.le
      (by have : 0 < y := (by linarith); positivity)

theorem Profile.shift {P : ℝ → ℝ} (h : Profile P) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x : ℝ, 0 ≤ x →
    ENNReal.ofReal (P (1+x)) ≤ C * wt P x ∧ wt P x ≤ C * ENNReal.ofReal (P (1+x)) := by
  obtain ⟨c,hc,hh⟩ := h.comp
  refine ⟨ENNReal.ofReal c,ENNReal.ofReal_ne_top,?_⟩
  intro x hx
  have h₁ : 1+x ≤ 2*max 1 x := by linarith [le_max_left (1:ℝ) x,le_max_right (1:ℝ) x]
  have h₂ : max 1 x ≤ 2*(1+x) := max_le (by linarith) (by linarith)
  have hx' : 1 ≤ 1+x := by linarith
  unfold wt
  simp only [← ENNReal.ofReal_mul (by linarith : 0 ≤ c)]
  exact ⟨ENNReal.ofReal_le_ofReal (hh _ _ hx' (le_max_left _ _) h₁ h₂),
    ENNReal.ofReal_le_ofReal (hh _ _ (le_max_left _ _) hx' h₂ h₁)⟩

theorem Angular.a_tail (h : Angular d b) (γ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {H₀ : ℝ} {f : Vel d → ℝ}, Gas H₀ f →
    normCost f (fun x => ENNReal.ofReal (A (beta d b) γ x)) ≤
      C * (diss (product γ b) f + ∫⁻ v, devSq f v) := by
  have hp := (h.profiles γ).1
  obtain ⟨C,hC,R,_,hc⟩ := h.family.a_tail hp
  obtain ⟨D,hD,hd⟩ := hp.shift
  refine ⟨D*C,by finiteness,?_⟩
  intro H₀ f hf
  rw [mul_assoc]
  refine le_trans (b:=D * normCost f (wt (rawA d (fun _ => b) γ))) ?_ ?_
  · unfold normCost
    rw [← lintegral_const_mul' _ _ hD]
    apply lintegral_mono; intro v
    simp only [weighted]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd _ (norm_nonneg v)).1 (zero_le _)
  · apply mul_le_mul_of_nonneg_left _ (zero_le _)
    refine (hc hf).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (zero_le _))
    rw [coreFn,lintegral_indicator (coreMeasSet R)]
    exact setLIntegral_le_lintegral _ _

end P23081.V3

