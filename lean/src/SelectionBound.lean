import Selection
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def eligible (s : ℕ) (z : Cloud) : ℝ := if s ≤ z.1 then 1 else 0

theorem eligibilityError (d : ℝ) (s : ℕ) (z : Cloud) :
    |eligible s z-1| ≤ |tupleCount d s z.1-1| := by
  by_cases h : s ≤ z.1
  · simp [eligible,h]
  · simp [eligible,h,tupleCount,Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]

theorem selectionBound {P : Measure Cloud} [IsProbabilityMeasure P] {d R : ℝ} {s : ℕ}
    (hi : Integrable (fun z : Cloud => tupleCount d s z.1) P)
    (hj : Integrable (fun z : Cloud => (tupleCount d s z.1-1)^2) P)
    (hb : (∫ z : Cloud, (tupleCount d s z.1-1)^2 ∂P) ≤ R)
    {K : Cloud → ℝ} (hm : Measurable K) (hk : ∀ z, K z ∈ Icc (0:ℝ) 1) :
    |selected P (eligible s) K - selected P (fun z => tupleCount d s z.1) K| ≤ 4*√R := by
  have he : Measurable (eligible s) := cloudMeas fun n => by
    change Measurable (fun _ : Sector n => if s ≤ n then (1:ℝ) else 0)
    exact measurable_const
  have hn (z) : 0 ≤ eligible s z := by unfold eligible; split <;> simp
  have hu : Integrable (eligible s) P := (integrable_const (1:ℝ)).mono' he.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn z)]
      unfold eligible
      split <;> simp)
  have ha : Integrable (fun z : Cloud => |tupleCount d s z.1-1|) P := (hi.sub (integrable_const _)).abs
  have hv := meanSquareJensen ha (by simpa only [sq_abs] using hj :
    Integrable (fun z : Cloud => |tupleCount d s z.1-1|^2) P)
  simp only [sq_abs] at hv
  have ht := Real.le_sqrt_of_sq_le (hv.trans hb)
  have hl := integral_mono (hu.sub (integrable_const (1:ℝ))).abs ha (eligibilityError d s)
  have h₁ := selectionChange hu hn hm hk
  have h₂ := selectionChange hi (fun z => tupleCountNonneg _ _ _) hm hk
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ (∫ z, K z ∂P) _).trans ?_
  exact (add_le_add h₁ h₂).trans (by
    change 2*(∫ z, |eligible s z-1| ∂P) + 2*(∫ z, |tupleCount d s z.1-1| ∂P) ≤ _
    have := hl.trans ht
    change (∫ z, |eligible s z-1| ∂P) ≤ _ at this
    linarith)
end P23081
