import GeneralSpin
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
namespace Speed
variable {g : ℝ → ℝ≥0∞} {H₀ : ℝ} {f : ℕ → Vel d → ℝ} {B : ℕ → Kernel} {C : ℝ≥0∞}

theorem gas_close (ha : AwayPositive g) (h : ∀ n, Gas H₀ (f n)) (hc : C ≠ ⊤) (hb : ∀ n, RotationBound d g (B n) C)
    (hd : Tendsto (fun n => diss (B n) (f n)) atTop (𝓝 0)) :
    SpinClose (fun n => rootPair (f n)) := by
  have hs : SpinFading g (fun n => rootPair (f n)) := by
    intro ε he
    have hh := ENNReal.Tendsto.const_mul hd (Or.inr hc)
    rw [mul_zero] at hh
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hh _ he] with n hn
    intro Q
    exact (hb n _ (rootPair_meas (h n).meas) Q).trans
      ((mul_le_mul_of_nonneg_left (root_le (B n) (h n).pos) (zero_le _)).trans hn)
  exact hs.close ha (fun n => rootPair_meas (h n).meas)
    (fun n => (h n).root_sq.tensor (h n).root_sq) (gas_ends h) (same_small _)

lemma normalizedPair_spin (f : Vel d → ℝ) (t : ℝ) (g : ℝ → ℝ≥0∞) (Q : Iso d) :
    spinCost g (normalizedPair f t) Q ≤ ENNReal.ofReal (t⁻¹^2) *
      spinCost g (fluctPair f) Q := by
  rw [spinCost,spinCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro p
  dsimp only [deltaSq,normalizedPair]
  rw [bell_collide,← mul_sub,← mul_sub,mul_left_comm (ENNReal.ofReal _)]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  rw [mul_pow,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  have hh : tensor2 bell bell p ≤ 1 :=
    mul_le_one₀ (bell_one _) (bell_pos _).le (bell_one _)
  have hp : 0 ≤ tensor2 bell bell p := mul_nonneg (bell_pos _).le (bell_pos _).le
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hp hh))

lemma normalized_bound {f : Vel d → ℝ} {t : ℝ} {H₀ : ℝ} (h : Gas H₀ f) (ht : 0 < t)
    (he : baseH f = ENNReal.ofReal (t^2)) {b : Kernel} {C δ : ℝ≥0∞}
    (hc : RotationBound d g b C) (hd : diss b f ≤ δ * baseH f) (Q : Iso d) :
    spinCost g (normalizedPair f t) Q ≤ δ*C := by
  have hh := (hc _ (fluctPair_meas h.meas) Q).trans
    (mul_le_mul_of_nonneg_left ((fluct_le b h.pos).trans hd) (zero_le _))
  refine (normalizedPair_spin f t g Q).trans ((mul_le_mul_of_nonneg_left hh (zero_le _)).trans ?_)
  rw [he,show ENNReal.ofReal (t⁻¹^2) * (C * (δ * ENNReal.ofReal (t^2))) =
    (ENNReal.ofReal (t⁻¹^2) * ENNReal.ofReal (t^2)) * (δ*C) by ring,cancel_normal ht,one_mul]

theorem normalize_spin [NeZero d] {F : ℕ → Vel d → ℝ} {t : ℕ → ℝ} {B : ℕ → Kernel}
    {H₀ : ℝ} (ha : AwayPositive g) {C : ℝ≥0∞} {δ : ℕ → ℝ≥0∞}
    (h : ∀ n, Gas H₀ (F n)) (ht : ∀ n, 0 < t n) (he : ∀ n, baseH (F n) = ENNReal.ofReal (t n^2))
    (hb : Tendsto (fun n => baseH (F n)) atTop (𝓝 0))
    (hc : C ≠ ⊤) (hr : ∀ n, RotationBound d g (B n) C)
    (hs : ∀ n, diss (B n) (F n) ≤ δ n * baseH (F n)) (hδ : Tendsto δ atTop (𝓝 0))
    (htight : Tight2 (fun n => normalized (F n) (t n))) :
    SpinClose (fun n => variation (normalized (F n) (t n)) anchorM) := by
  have hf : SpinFading g (fun n => normalizedPair (F n) (t n)) := by
    intro ε hε
    have hh := ENNReal.Tendsto.mul_const hδ (Or.inr hc)
    rw [zero_mul] at hh
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hh _ hε] with n hn
    exact fun Q => (normalized_bound (h n) (ht n) (he n) (hr n) (hs n) Q).trans hn
  have hi (n) := (h n).normalized_sq (t n)
  have hj (n) := (h n).normalized_mass (ht n) (he n)
  refine hf.close ha (fun n => normalizedPair_meas (h n).meas _) (fun n => (hi n).variation anchorM_sq)
    (variation_ends hi (fun n => (hj n).le) htight anchorM_sq
      (fixed_diffuse fun x => (anchorM_bound x).trans (maxwell_one x))) ?_
  unfold DifferenceSmall
  simp only [fun n => normalizedPair_cost (h n) (ht n) (he n)]
  exact hb

end Speed
end P23081.V3

