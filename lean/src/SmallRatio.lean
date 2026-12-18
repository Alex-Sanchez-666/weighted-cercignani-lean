import NormalizedPair
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {t s : ℝ} {f : Vel d → ℝ}

lemma cancel_normal (ht : 0 < t) : ENNReal.ofReal (t⁻¹^2) * ENNReal.ofReal (t^2) = 1 := by
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow,inv_mul_cancel₀ ht.ne',one_pow,ENNReal.ofReal_one]

lemma normalized_bound {H₀ : ℝ} (h : Gas H₀ f) (ht : 0 < t)
    (he : baseH f = ENNReal.ofReal (t^2)) {b : Kernel} {C δ : ℝ≥0∞} {γ : ℝ}
    (hc : RotationBound d γ b C) (hd : diss b f ≤ δ * baseH f) (Q : Iso d) :
    spinCost (kinetic γ) (normalizedPair f t) Q ≤ δ*C := by
  have hh := (hc _ (fluctPair_meas h.meas) Q).trans
    (mul_le_mul_of_nonneg_left ((fluct_le b h.pos).trans hd) (zero_le _))
  refine (normalizedPair_spin f t γ Q).trans ((mul_le_mul_of_nonneg_left hh (zero_le _)).trans ?_)
  rw [he,show ENNReal.ofReal (t⁻¹^2) * (C * (δ * ENNReal.ofReal (t^2))) =
    (ENNReal.ofReal (t⁻¹^2) * ENNReal.ofReal (t^2)) * (δ*C) by ring,cancel_normal ht,one_mul]

lemma base_tendsto [NeZero d] {F : ℕ → Vel d → ℝ} {H₀ : ℝ} (h : ∀ n, Gas H₀ (F n))
    (he : Strong2 (root ∘ F) (root maxwell)) :
    Tendsto (fun n => baseH (F n)) atTop (𝓝 0) := by
  have hm : SqInt (root (maxwell (d:=d))) := by
    refine ⟨root_meas maxwell_cont.measurable,?_⟩
    simp only [root,sq_sqrt (maxwell_pos _).le]
    exact M_int
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (he.cost (fun n => (h _).root_sq) hm) (fun n => zero_le _) (fun n => baseH_le _)

theorem normalize_spin [NeZero d] {F : ℕ → Vel d → ℝ} {t : ℕ → ℝ} {B : ℕ → Kernel}
    {γ H₀ : ℝ} {C : ℝ≥0∞} {δ : ℕ → ℝ≥0∞}
    (h : ∀ n, Gas H₀ (F n)) (ht : ∀ n, 0 < t n) (he : ∀ n, baseH (F n) = ENNReal.ofReal (t n^2))
    (hb : Tendsto (fun n => baseH (F n)) atTop (𝓝 0))
    (hc : C ≠ ⊤) (hr : ∀ n, RotationBound d γ (B n) C)
    (hs : ∀ n, diss (B n) (F n) ≤ δ n * baseH (F n)) (hδ : Tendsto δ atTop (𝓝 0))
    (htight : Tight2 (fun n => normalized (F n) (t n))) :
    SpinClose (fun n => variation (normalized (F n) (t n)) anchorM) := by
  have hf : SpinFading γ (fun n => normalizedPair (F n) (t n)) := by
    intro ε hε
    have hh := ENNReal.Tendsto.mul_const hδ (Or.inr hc)
    rw [zero_mul] at hh
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hh _ hε] with n hn
    exact fun Q => (normalized_bound (h n) (ht n) (he n) (hr n) (hs n) Q).trans hn
  have hi (n) := (h n).normalized_sq (t n)
  have hj (n) := (h n).normalized_mass (ht n) (he n)
  refine hf.close (fun n => normalizedPair_meas (h n).meas _) (fun n => (hi n).variation anchorM_sq)
    (variation_ends hi (fun n => (hj n).le) htight anchorM_sq
      (fixed_diffuse fun x => (anchorM_bound x).trans (maxwell_one x))) ?_
  unfold DifferenceSmall
  simp only [fun n => normalizedPair_cost (h n) (ht n) (he n)]
  exact hb

end P23081.V3

