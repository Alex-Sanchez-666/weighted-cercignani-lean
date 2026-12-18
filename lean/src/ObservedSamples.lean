import ObservedScores
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {h : R3 → ℝ} {T r A B c C : ℝ} {g : ℝ → GasField}

open InformationTheory

theorem SelectedCloud.best (z : SelectedCloud h T r A B c C g) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ e ∈ Ioc 0 r,
      klDiv (countLaw (δ^2)⁻¹ δ) (poissonLaw (δ^2)⁻¹) ≤ ENNReal.ofReal countCostConst ∧
      klDiv (profileLaw (normalizedOne (firstSeries (g e) δ 0)))
        (profileLaw (gasSection (g e) 0)) ≤ ENNReal.ofReal (2*(excludedCoeff*δ)^2) ∧
      |(optimalCost h e δ 0).toReal - δ/(12*√π)| ≤ baselineError*δ^2 ∧
      ∀ t ∈ Icc 0 T,
        optimalCost h e δ t ≠ ⊤ ∧
        |(optimalCost h e δ t).toReal - (optimalCost h e δ 0).toReal -
          (cloudEntropy (g e) t).toReal| ≤
          manyRate treeRadius (T*|budgetRate A|)*bridgeScale δ diameterPower ∧
        ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ |log δ| →
          klDiv (pooledTuple (physicalSeries (g e) δ t (s:=s)))
            (sample (profileLaw (gasSection (g e) t)) s) ≤
              ENNReal.ofReal (fewRate treeRadius 1*bridgeScale δ diameterPower) ∧
          OrdinaryBounds h (g e) e δ t s := by
  filter_upwards [z.base.uniform,z.base.paperBest z.profile,
    uniform_ordinary z.short z.base z.profile] with δ hd hu ho
  intro e he
  have hw := (z.solution e he).1
  obtain ⟨_,_,hi,hs⟩ := hd.2.2.2 _ he _ hw
  obtain ⟨hb,hk,hT⟩ := hu _ he _ hw
  refine ⟨hi.2.2.1,hk,hb,fun t ht => ⟨(hT t ht).1,?_,?_⟩⟩
  · rw [budget_real hw ht,hw.paperBudget]
    exact (hT t ht).2
  intro s h₁ h₂
  exact ⟨((hs t ht).2.2.2.2.2 s h₁ h₂).1,ho _ he _ hw t ht s h₁ h₂⟩

theorem SelectedCloud.optimizer (z : SelectedCloud h T r A B c C g) {e t δ : ℝ}
    (he : e ∈ Ioc 0 r) (ht : t ∈ Icc 0 T) (hd : δ ∈ Ioc 0 1) :
    let P := (initialEnsemble h e δ).map (fun y => evolve δ y t)
    let F := unorderedRisk P (countLaw (δ^2)⁻¹ δ)
    ∃ u : SamplerProfile, u.val = normalizedOne (firstSeries (g e) δ t) ∧
      F u = (⨅ a, F a) ∧ F u ≠ ⊤ ∧
      ∀ a : SamplerProfile, F a = (⨅ j, F j) ↔ a.val =ᵐ[volume] u.val :=
  ((z.solution e he).1.paperOptimizer z.profile ht hd).2

end P23081.V3

