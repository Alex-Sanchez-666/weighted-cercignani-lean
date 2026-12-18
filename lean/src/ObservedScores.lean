import ObservedCost
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {h : R3 → ℝ} {T r A B c C : ℝ} {g : ℝ → GasField}

theorem SelectedCloud.twoscores (z : SelectedCloud h T r A B c C g) :
    ∃ b D : ℝ, 0 < b ∧ b < D ∧
      ∀ {ι : Type} {l : Filter ι} {δ ε : ι → ℝ}, JointScale l δ ε →
      Tendsto (fun i => (initialEnsemble h (ε i) (δ i)).real
        {y | ∀ a, a = slowScore ∨ a = fastScore →
          snapshotCost h (g (ε i)) (ε i) (δ i) T - snapshotCost h (g (ε i)) (ε i) (δ i) 0 ∈
            Icc (b*(speedReading a (δ i) T y)^2) (D*(speedReading a (δ i) T y)^2)}) l (𝓝 1) ∧
      ∀ η : ℝ, 0 < η → Tendsto (fun i => (initialEnsemble h 0 (δ i)).real
        {y | ∃ a, (a = slowScore ∨ a = fastScore) ∧ η*ε i ≤ |speedReading a (δ i) T y|})
        l (𝓝 0) := by
  obtain ⟨b,D,hb,hD,hr⟩ := z.base.uniformTwoScores z.profile
  refine ⟨b,D,hb,hD,?_⟩
  intro ι l δ ε hj
  have he : ∀ᶠ i in l, ε i ∈ Ioc 0 r :=
    hj.2.1.eventually (Ioc_mem_nhdsGT z.base.radius.1)
  obtain ⟨hd,hu⟩ := hr (g:=fun i => g (ε i)) hj (he.mono fun i hi => z.solution _ hi)
  refine ⟨hd.congr' ?_,hu⟩
  filter_upwards [hj.1.eventually z.base.uniform,he] with i hv hi
  have hw := (z.solution _ hi).1
  have hh := snapshot_rise hw z.profile (right_mem_Icc.mpr z.base.time.pos.le)
    hv.1 hv.2.1 (hv.2.2.2 _ hi _ hw).1
  dsimp only [compared]
  rw [hh]

end P23081.V3

