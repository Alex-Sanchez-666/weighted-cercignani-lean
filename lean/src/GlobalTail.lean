import WeightLimit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ} {f : Vel d → ℝ} {H₀ γ : ℝ} {b : Kernel}

lemma weighted_core_bound (P : ℝ → ℝ) (f : Vel d → ℝ)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) {R : ℝ} (h : ∀ x ≤ R, wt P x ≤ A) (n : ℝ≥0∞) :
    (∫⁻ v, coreFn R (weighted f (capWt P n)) v) ≤ A * ∫⁻ v, coreFn R (devSq f) v := by
  rw [← lintegral_const_mul' _ _ hA]
  refine lintegral_mono fun v => ?_
  by_cases hv : ‖v‖ ≤ R
  · simp only [coreFn,indicator_of_mem (show v ∈ {u | ‖u‖ ≤ R} from hv)]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (h _ hv)) (zero_le _)
  · simp [coreFn,hv]

theorem AngularFamily.a_tail (a : AngularFamily d b) (h : Profile (rawA d b γ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ R : ℝ, 0 < R ∧
    ∀ {H₀ : ℝ} {f : Vel d → ℝ}, Gas H₀ f →
    normCost f (wt (rawA d b γ)) ≤ C * (diss (coupled γ b) f + ∫⁻ v, coreFn R (devSq f) v) := by
  obtain ⟨C,hC,N,hstep⟩ := a.tail_step h
  have he := (leakage_decay d N hC).eventually
    (gt_mem_nhds (show (0:ℝ≥0∞) < 2⁻¹ by norm_num))
  obtain ⟨L,hL,hlim⟩ := ((eventually_L d).and he).exists
  obtain ⟨A,hA,ha⟩ := h.local_bound (8*L)
  have hc := price_finite a.dim hC L
  refine ⟨2*(A+price d C L),by finiteness,8*L,by linarith [hL.1],?_⟩
  intro H₀ f hf
  rw [normCost_limit h hf.meas]
  apply iSup_le; intro n
  have hx := hf.cap_cost_finite (rawA d b γ) (ENNReal.natCast_ne_top n)
  rw [mul_assoc]
  apply absorb_half hx (le_of_lt hlim)
  conv_lhs => rw [normCost_tails (8*L)]
  refine (add_le_add (weighted_core_bound _ _ hA ha _) (hstep L hL n hf)).trans ?_
  rw [← add_assoc,add_comm (A*_),mul_add (A+price d C L)]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right le_add_self (zero_le _))
    (mul_le_mul_of_nonneg_right le_self_add (zero_le _))) le_rfl

theorem AngularFamily.tail_absorb (a : AngularFamily d b) (h : Profile (rawA d b γ))
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∀ {H₀ : ℝ} {f : Vel d → ℝ}, Gas H₀ f →
    tailCost f (wt (rawA d b γ)) R ≤
      K * diss (coupled γ b) f + ε * normCost f (wt (rawA d b γ)) := by
  obtain ⟨C,hC,N,hstep⟩ := a.tail_step h
  obtain ⟨L,hL,hlim⟩ := ((eventually_L d).and
    ((leakage_decay d N hC).eventually (gt_mem_nhds he))).exists
  refine ⟨8*L,by linarith [hL.1],price d C L,price_finite a.dim hC L,?_⟩
  intro _ f hf
  have hk := hstep L hL ⊤ hf
  have hw : capWt (rawA d b γ) ⊤ = wt (rawA d b γ) := by funext x; simp [capWt]
  rw [hw] at hk
  exact hk.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_of_lt hlim) (zero_le _)))

theorem AngularFamily.cost_finite (a : AngularFamily d b) (h : Profile (rawA d b γ))
    (hf : Gas H₀ f) (hd : diss (coupled γ b) f ≠ ⊤) :
    normCost f (wt (rawA d b γ)) ≠ ⊤ := by
  obtain ⟨C,hC,R,_,hc⟩ := a.a_tail h
  apply ne_of_lt (lt_of_le_of_lt (hc hf) ?_)
  have hh : (∫⁻ v, coreFn R (devSq f) v) ≤ 2 := by
    rw [coreFn,lintegral_indicator (coreMeasSet R)]
    exact (setLIntegral_le_lintegral _ _).trans hf.deviation_bound
  have he := ne_of_lt (lt_of_le_of_lt hh (by finiteness : (2:ℝ≥0∞) < ⊤))
  finiteness

end P23081.V3

