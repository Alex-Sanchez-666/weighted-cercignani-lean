import SignedStep
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {P : ℝ → ℝ} {f : Vel d → ℝ} {γ : ℝ} {b : Kernel}

lemma SqInt.cap_full (hf : SqInt f) (P : ℝ → ℝ) {n : ℝ≥0∞} (hn : n ≠ ⊤) :
    fullCost f (capWt P n) ≠ ⊤ := by
  have hx : sqCost f ≠ ⊤ := by rw [hf.cost]; finiteness
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hn hx) ?_
  rw [sqCost,← lintegral_const_mul' _ _ hn]
  exact lintegral_mono fun v => mul_le_mul_of_nonneg_right (min_le_right _ _) (zero_le _)

theorem fullCost_limit (h : Profile P) (hf : Measurable f) :
    fullCost f (wt P) = ⨆ n : ℕ, fullCost f (capWt P n) := by
  have hm : Monotone (fun n : ℕ => sqWeighted f (capWt P n)) := by
    intro n m hnm v
    exact mul_le_mul_of_nonneg_right (min_le_min le_rfl (Nat.cast_le.mpr hnm)) (zero_le _)
  unfold fullCost
  rw [← lintegral_iSup (μ:=volume) (fun n => sqWeighted_meas hf (h.cap_meas n)) hm]
  apply lintegral_congr; intro v
  simp only [sqWeighted,← ENNReal.iSup_mul,cap_limit]

theorem fullCost_tails (R : ℝ) (W : ℝ → ℝ≥0∞) (f : Vel d → ℝ) :
    fullCost f W = (∫⁻ v, coreFn R (sqWeighted f W) v) + farCost f W R := by
  rw [farCost,tailFn,lintegral_indicator (tailMeasSet R),coreFn,lintegral_indicator (coreMeasSet R),fullCost,
    ← lintegral_add_compl _ (coreMeasSet R)]
  simp only [compl_setOf,not_le]

lemma sqWeighted_core_bound (P : ℝ → ℝ) (f : Vel d → ℝ)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) {R : ℝ} (h : ∀ x ≤ R, wt P x ≤ A) (n : ℝ≥0∞) :
    (∫⁻ v, coreFn R (sqWeighted f (capWt P n)) v) ≤ A * ∫⁻ v, coreFn R (field2 f) v := by
  rw [← lintegral_const_mul' _ _ hA]
  refine lintegral_mono fun v => ?_
  by_cases hv : ‖v‖ ≤ R
  · simp only [coreFn,indicator_of_mem (show v ∈ {u | ‖u‖ ≤ R} from hv)]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (h _ hv)) (zero_le _)
  · simp [coreFn,hv]

theorem AngularFamily.linear_tail (a : AngularFamily d b) (h : Profile (rawA d b γ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ R : ℝ, 0 < R ∧
    ∀ {f : Vel d → ℝ}, SqInt f →
    fullCost f (wt (rawA d b γ)) ≤ C * (dirForm (coupled γ b) (changePair f) + ∫⁻ v, coreFn R (field2 f) v) := by
  obtain ⟨C,hC,N,hstep⟩ := a.lin_step h
  have he := (leakage_decay d N hC).eventually
    (gt_mem_nhds (show (0:ℝ≥0∞) < 2⁻¹ by norm_num))
  obtain ⟨L,hL,hlim⟩ := ((eventually_L d).and he).exists
  obtain ⟨A,hA,ha⟩ := h.local_bound (8*L)
  have hc := price_finite a.dim hC L
  refine ⟨2*(A+price d C L),by finiteness,8*L,by linarith [hL.1],?_⟩
  intro f hf
  rw [fullCost_limit h hf.meas]
  apply iSup_le; intro n
  have hx := hf.cap_full (rawA d b γ) (ENNReal.natCast_ne_top n)
  rw [mul_assoc]
  apply absorb_half hx (le_of_lt hlim)
  conv_lhs => rw [fullCost_tails (8*L)]
  refine (add_le_add (sqWeighted_core_bound _ _ hA ha _) (hstep L hL n hf.meas)).trans ?_
  rw [← add_assoc,add_comm (A*_),mul_add (A+price d C L)]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right le_add_self (zero_le _))
    (mul_le_mul_of_nonneg_right le_self_add (zero_le _))) le_rfl


end P23081.V3

