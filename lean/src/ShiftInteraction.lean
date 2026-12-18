import PacketData
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

abbrev Template (d : ℕ) := (Vel d → ℝ) → Vel d → Prop
def Interaction (B : Kernel) (P : ℝ → ℝ) (f : Vel d → ℝ) (H : Template d) (C R : ℝ) :=
  ∀ {g h : Vel d → ℝ} {u v : Vel d}, H g u → H h v →
    ‖u‖ ≤ R → ‖v‖ ≤ R → (u=v ∨ R ≤ ‖u-v‖) →
    PairBudget B f g h (C * P (max 1 ‖u-v‖))

variable {B : Kernel} {P : ℝ → ℝ} {f g h j : Vel d → ℝ} {H : Template d}
    {u v : Vel d} {C E R a x : ℝ}

lemma Interaction.same (hI : Interaction B P f H C R) (hg : H g u)
    (hu : ‖u‖ ≤ R) : PairBudget B f g g (C * P 1) := by
  simpa using hI hg hg hu hu (Or.inl rfl)

lemma Interaction.far (hI : Interaction B P f H C R) (he : dyad P E)
    (hc : 0 < C) (hr : 1 ≤ R) (hg : H g u) (hh : H h v)
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hs : R ≤ ‖u-v‖) :
    PairBudget B f g h (C * (E * P R)) := by
  have ht := hr.trans hs
  apply (hI hg hh hu hv (Or.inr hs)).mono
  rw [max_eq_right ht]
  exact mul_le_mul_of_nonneg_left
    (he _ _ ht hr (by linarith [norm_sub_le u v]) (by linarith)) hc.le

lemma Interaction.trio [NeZero d] (hI : Interaction B P f H C R) (he : dyad P E)
    (hc : 0 < C) (hr : 1 ≤ R) (hu : ‖u‖ = R)
    (hB : Measurable (uncurry B)) (hf : Measurable f)
    (hp : ∀ v, 0 < f v) (hu' : f = V3.trio g h j a)
    (mg : Measurable g) (mh : Measurable h) (mj : Measurable j)
    (ha : 0 ≤ a) (hm : a ≤ 1) (hx : PairBudget B f g g x)
    (hg : H g 0) (hh : H h u) (hj : H j (-u)) :
    diss B f ≤ ENNReal.ofReal (x + 6*a*(C*(E*P R)) + 2*a^2*(C*P 1)) := by
  have h₀ : ‖(0 : Vel d)‖ ≤ R := by rw [norm_zero]; linarith
  have h₁ : ‖-u‖ ≤ R := by rw [norm_neg,hu]
  have h₂ : R ≤ ‖u - -u‖ := by
    rw [sub_neg_eq_add,← two_smul ℝ u,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),hu]
    linarith
  apply trio_cost hB hf hp hu' mg mh mj ha hm hx
  · exact hI.far he hc hr hg hh h₀ hu.le (by simp [hu])
  · exact hI.far he hc hr hg hj h₀ h₁ (by simp [hu])
  · exact hI.far he hc hr hh hg hu.le h₀ (by simp [hu])
  · exact hI.far he hc hr hj hg h₁ h₀ (by simp [hu])
  · exact hI.same hh hu.le
  · exact hI.same hj h₁
  · exact hI.far he hc hr hj hh h₁ hu.le (by rw [norm_sub_rev]; exact h₂)
  · exact hI.far he hc hr hh hj hu.le h₁ h₂

end P23081.V3

