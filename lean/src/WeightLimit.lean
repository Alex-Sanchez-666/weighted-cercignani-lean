import WeightedTail
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ} {f : Vel d → ℝ} {H₀ : ℝ}

theorem Profile.local_bound (h : Profile P) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x ≤ R, wt P x ≤ C := by
  obtain ⟨N,hN⟩ := h.polynomial
  refine ⟨ENNReal.ofReal ((2*max 1 R)^N * P 1), ENNReal.ofReal_ne_top,?_⟩
  intro x hx
  have hx' : (1:ℝ) ≤ max 1 x := le_max_left _ _
  apply ENNReal.ofReal_le_ofReal
  refine (hN _ 1 hx' le_rfl).trans ?_
  apply mul_le_mul_of_nonneg_right _ (h.pos _ le_rfl).le
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_one]
  exact max_le (max_le_max le_rfl hx)
    ((div_le_self zero_le_one hx').trans (le_max_left _ _))

lemma Gas.cap_cost_finite (h : Gas H₀ f) (P : ℝ → ℝ) {n : ℝ≥0∞} (hn : n ≠ ⊤) :
    normCost f (capWt P n) ≠ ⊤ := by
  have hh : normCost f (capWt P n) ≤ n*2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.deviation_bound (zero_le _))
    rw [← lintegral_const_mul' _ _ hn]
    exact lintegral_mono fun v => mul_le_mul_of_nonneg_right (min_le_right _ _) (zero_le _)
  exact ne_of_lt (lt_of_le_of_lt hh (by finiteness))

lemma cap_limit (P : ℝ → ℝ) (x : ℝ) : (⨆ n : ℕ, capWt P n x) = wt P x := by
  apply le_antisymm (iSup_le fun n => min_le_left _ _)
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (wt_fin P x)
  exact le_iSup_of_le n (min_eq_left hn.le).symm.le

theorem normCost_limit (h : Profile P) (hf : Measurable f) :
    normCost f (wt P) = ⨆ n : ℕ, normCost f (capWt P n) := by
  have hm : Monotone (fun n : ℕ => weighted f (capWt P n)) := by
    intro n m hnm v
    exact mul_le_mul_of_nonneg_right (min_le_min le_rfl (Nat.cast_le.mpr hnm)) (zero_le _)
  unfold normCost
  rw [← lintegral_iSup (μ:=volume) (fun n => weighted_meas hf (h.cap_meas n)) hm]
  apply lintegral_congr; intro v
  simp only [weighted,← ENNReal.iSup_mul,cap_limit]

theorem absorb_half {x y ε : ℝ≥0∞} (hx : x ≠ ⊤) (he : ε ≤ 2⁻¹)
    (h : x ≤ y + ε*x) : x ≤ 2*y := by
  have hh := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (zero_le _)))
  have hx' : (2:ℝ≥0∞)⁻¹*x ≤ y := by
    apply (ENNReal.add_le_add_iff_right (a:=2⁻¹*x) (by finiteness)).mp
    rw [← add_mul,ENNReal.inv_two_add_inv_two,one_mul]
    exact hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hx' (zero_le _))
  rw [← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by finiteness),one_mul]

end P23081.V3

