import KernelParam
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {μ : Measure ℝ} {b : ℝ → ℝ} {L r : ℝ}

theorem mono_H (hi : Integrable (fun θ : ℝ => θ^2) μ) {a c : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ c) : H μ a ≤ H μ c := by
  apply integral_mono (intH hi _) (intH hi _)
  intro θ
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hc 2) (sq_nonneg θ))

theorem shift_upper (γ : ℝ) (hr : 1 ≤ r) : (1+r)^γ ≤ 2^|γ| * r^γ := by
  have hp : 0 < r := by linarith
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hp _), ← Real.div_rpow (by positivity) hp.le]
  apply le_trans (Real.rpow_le_rpow_of_exponent_le ((one_le_div hp).mpr (by linarith)) (le_abs_self _))
  exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hp).mpr (by linarith)) (abs_nonneg _)

theorem Angular.A_le (h : Angular d b) (γ : ℝ) (hr : 1 ≤ r) :
    A (beta d b) γ r ≤ 4 * 2^|γ| * r^γ * H (beta d b) r := by
  have ho := (mono_H h.second (by linarith : 0 ≤ 1+r) (by linarith : 1+r ≤ 2*r)).trans
    (angular_scale h.second r 2 (by norm_num)).1
  have hh := (positive_cost h.second h.nonzero (by linarith : 0 < 1+r)).1
  have hp : 0 < r := by linarith
  refine (mul_le_mul (shift_upper γ hr) ho hh.le (by positivity)).trans_eq ?_
  ring

def accumConst (d : ℕ) (γ : ℝ) := ENNReal.ofReal (16 * 2^|γ|) * (area d)⁻¹

theorem accumConst_fin (hd : 2 ≤ d) (γ : ℝ) : accumConst d γ ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (area_pos hd).ne')

theorem accumConst_pos (d : ℕ) (γ : ℝ) : 0 < accumConst d γ :=
  ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (ENNReal.inv_pos.mpr (area_fin _)).ne'

theorem Angular.accumulate (h : Angular d b) (γ : ℝ) (hL : 1 ≤ L) (hr : 4*L ≤ r)
    {Z : Dir d → ℝ} (hZ : Measurable Z) :
    ENNReal.ofReal (A (beta d b) γ r) * avgAdvance b L r (inc Z) ≤
    accumConst d γ * ENNReal.ofReal (L^2 * r^γ) *
      ∫⁻ p, foldB b (arc p) * inc Z p ∂surfPair d := by
  have hp : 0 < r := by linarith
  let c := ENNReal.ofReal (4 * 2^|γ| * r^γ) * (area d)⁻¹
  have ha : ENNReal.ofReal (A (beta d b) γ r) ≤ c * zMass d b r := by
    refine (ENNReal.ofReal_le_ofReal (h.A_le γ (by linarith))).trans_eq ?_
    unfold c zMass
    rw [ENNReal.ofReal_mul (by positivity),mul_assoc _ (area d)⁻¹,← mul_assoc (area d)⁻¹,
      ENNReal.inv_mul_cancel (area_pos h.dim).ne' (area_fin _),one_mul]
  rw [h.average _ _ (inc_meas hZ)]
  apply le_trans (mul_le_mul_of_nonneg_right ha (zero_le _))
  rw [mul_assoc,← mul_assoc (zMass _ _ _),ENNReal.mul_inv_cancel (h.mass_pos hp).ne'
    (zMass_fin _ _ _),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (orbit_accumulation h.meas hL hr hZ) (zero_le c))
  rw [← mul_assoc]
  refine le_of_eq (congrArg (· * _) ?_)
  unfold c accumConst
  rw [mul_right_comm,mul_right_comm (ENNReal.ofReal (16 * 2^|γ|)),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

/-- Lemma 4.2. The same probability works for every real measurable representative,
including all representatives of square integrable functions. -/
theorem accumulation (h : Angular d b) (γ : ℝ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧ ∀ L r : ℝ, 1 ≤ L → 4*L ≤ r →
    ∃ P : Dir d → Measure (Dir d), Measurable P ∧ (∀ k, IsProbabilityMeasure (P k)) ∧
    (∀ k, ∀ᵐ σ ∂P k, arc (k,σ) ∈ Icc (L/r) (π/2)) ∧
    (∀ F : Pair d → ℝ≥0∞, Measurable F →
      (∫⁻ k, ∫⁻ σ, F (σ,k) ∂P k ∂surf d) = ∫⁻ k, ∫⁻ σ, F (k,σ) ∂P k ∂surf d) ∧
    (∀ Z : Dir d → ℝ, Measurable Z →
      ENNReal.ofReal (A (beta d b) γ r) * (∫⁻ k, ∫⁻ σ, inc Z (k,σ) ∂P k ∂surf d) ≤
      C * ENNReal.ofReal (L^2 * r^γ) * ∫⁻ p, foldB b (arc p) * inc Z p ∂surfPair d) := by
  refine ⟨accumConst d γ, accumConst_pos _ _, accumConst_fin h.dim _, ?_⟩
  intro L r hL hr
  refine ⟨advance b L r, ?_, h.advance_prob (by linarith) L, advance_support h.meas hL hr,
    fun _ hf => h.symmetric L r hf, fun _ hz => h.accumulate γ hL hr hz⟩
  exact param_advance (b:=fun _ : Dir d => b) (h.meas.comp measurable_snd)
    measurable_const measurable_const measurable_id

end P23081.V3

