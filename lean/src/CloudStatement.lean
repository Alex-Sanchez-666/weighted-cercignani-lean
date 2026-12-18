import CloudDissipation
import SampleLimits
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {h : R3 → ℝ} {T r A B c C e : ℝ}

def cloudEntropy (f : GasField) (t : ℝ) :=
  ∫⁻ s in Ioc 0 t, ∫⁻ x, diss cloudKernel (f s x)

/-- Use the same time and amplitude window for both macroscopic signals,
    the full nonnegative Boltzmann integral and the sampling estimates. -/
theorem cloud (hp : GasProfile h) :
    ∃ T r A B c C, 0 < T ∧ T ≤ treeWindow ∧ 0 < r ∧ 0 < c ∧ 0 < C ∧
      PaperCloud h T r A B c C ∧
      (∀ e ∈ Ioc 0 r, ∃ f, CloudWindow h T e A B f ∧
        (∀ g, GasMild h e T g → ∀ t ∈ Icc 0 T, ∀ x v, f t x v = g t x v) ∧
        cloudEntropy f T ∈ Icc (ENNReal.ofReal (c*e^2)) (ENNReal.ofReal (C*e^2))) ∧
      (∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ e ∈ Ioc 0 r, ∀ f : GasField, CloudWindow h T e A B f →
        ∀ t ∈ Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ |log δ| → OrdinaryBounds h f e δ t s) := by
  obtain ⟨T,r,A,B,c,C,ht,p⟩ := sampling_window hp
  refine ⟨T,r,A,B,c,C,p.time.pos,ht,p.radius.1,p.lower,p.upper,p,?_,uniform_ordinary ht p hp⟩
  intro e he
  obtain ⟨f,hw,hf⟩ := p.mild e he
  refine ⟨f,hw,fun _ hg => GasMild.unique hw.time hw.mild hg,?_⟩
  unfold cloudEntropy
  rw [← cloud_budget hw (right_mem_Icc.mpr p.time.pos.le)]
  exact ⟨ENNReal.ofReal_le_ofReal hf.1, ENNReal.ofReal_le_ofReal hf.2⟩

end P23081.V3

