import BranchTime
open MeasureTheory Real Set Filter Topology
namespace P23081

abbrev TreeField := (s : ℕ) → ℝ → GasTuple s → ℝ
abbrev TreeDomain := (s : ℕ) → ℝ → Set (GasTuple s)

def TreeBound (D : TreeDomain) (p : TreeField) (R c T M : ℝ) : Prop :=
  ∀ s t, t ∈ Icc 0 T → ∀ x ∈ D s t, |p s t x| ≤ M * treeCap R c t (treeEnergy x) s

def TreeExpansion (D : TreeDomain) (p : TreeField) (d R c T : ℝ) : Prop :=
  ∀ s t, t ∈ Icc 0 T → ∀ x ∈ D s t, ∃ y : ℝ → GasTuple s,
    (∀ᵐ r ∂volume.restrict (Ioc 0 t), treeEnergy (y r) = treeEnergy x ∧
      ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ n ∂surface, attachParticle d (y r) i w n ∈ D (s+1) r) ∧
    |p s t x| ≤ treeCap R c 0 (treeEnergy x) s +
      ∫ r in Ioc 0 t, ∑ i : Fin s, branchIntegral d (p (s+1) r) (y r) i

variable {D : TreeDomain} {p : TreeField} {d R c T M : ℝ}

theorem TreeExpansion.improve (h : TreeExpansion D p d R c T)
    (hr : 0 ≤ R) (hc : 2*R*treeRate ≤ c) (ht : c*T ≤ 1/16)
    (hm : 0 ≤ M) (hb : TreeBound D p R c T (1+M)) :
    TreeBound D p R c T (1+M/2) := by
  intro s t hT x hx
  obtain ⟨y,hy,he⟩ := h s t hT x hx
  have hcn : 0 ≤ c := le_trans (by have := treeRateNonneg; positivity) hc
  have hh : (∫ r in Ioc 0 t, ∑ i : Fin s, branchIntegral d (p (s+1) r) (y r) i) ≤
      (1+M)/2 * (treeCap R c t (treeEnergy x) s - treeCap R c 0 (treeEnergy x) s) := by
    apply branchTime hr hc hT.1 (by positivity) (treeEnergyNonneg _) s
    filter_upwards [hy,ae_restrict_mem measurableSet_Ioc] with r h₁ h₂
    have hu : r ∈ Icc 0 T := ⟨h₂.1.le,h₂.2.trans hT.2⟩
    constructor
    · exact Finset.sum_nonneg fun i _ => integral_nonneg fun w =>
        integral_nonneg fun n => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [← h₁.1]
    apply branchSum hr ((mul_le_mul_of_nonneg_left hu.2 hcn).trans ht) (by positivity)
    intro i
    filter_upwards [h₁.2 i] with w hw
    exact hw.mono fun n hn => hb (s+1) r hu _ hn
  have hmono : treeCap R c 0 (treeEnergy x) s ≤ treeCap R c t (treeEnergy x) s := by
    unfold treeCap
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (treeEnergyNonneg x)
    unfold decay
    linarith [mul_nonneg hcn hT.1]
  linarith [mul_nonneg hm (treeCapNonneg hr c 0 (treeEnergy x) s)]

theorem TreeExpansion.uniform (h : TreeExpansion D p d R c T)
    (hr : 0 ≤ R) (hc : 2*R*treeRate ≤ c) (ht : c*T ≤ 1/16)
    (hm : 0 ≤ M) (hb : TreeBound D p R c T M) :
    TreeBound D p R c T 1 := by
  have hi (k : ℕ) : TreeBound D p R c T (1+(1/2:ℝ)^k*M) := by
    induction k with
    | zero =>
      intro s t hT x hx
      exact (hb s t hT x hx).trans (mul_le_mul_of_nonneg_right
        (by simp) (treeCapNonneg hr _ _ _ _))
    | succ k ih =>
      rw [show (1/2:ℝ)^(k+1)*M = (1/2:ℝ)^k*M/2 by rw [pow_succ]; ring]
      exact h.improve hr hc ht (by positivity) ih
  intro s t hT x hx
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have hv := ((tendsto_const_nhds (x := (1:ℝ))).add (hu.mul_const M)).mul_const
    (treeCap R c t (treeEnergy x) s)
  simpa using le_of_tendsto_of_tendsto tendsto_const_nhds hv
    (Eventually.of_forall fun k => hi k s t hT x hx)
end P23081
