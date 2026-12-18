import CommonWindow
import InversePowers
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

/-- One family on a common interval. Both probability limits hold for every
joint approach satisfying the indicated scale assumptions. -/
theorem paperJoint (hp : GasProfile h) :
    ∃ T r A B c C, PaperCloud h T r A B c C ∧
      ∃ g : ℝ → GasField,
        (∀ e ∈ Ioc 0 r, CloudWindow h T e A B (g e) ∧
          gasBudget (g e) T ∈ Icc (c*e^2) (C*e^2)) ∧
        ∀ {ι : Type} {l : Filter ι} {δ ε : ι → ℝ}, JointScale l δ ε →
          (∃ b D : ℝ, 0 < b ∧ b < D ∧
            Tendsto (fun i => (initialEnsemble h (ε i) (δ i)).real
              (compared h (g (ε i)) (ε i) (δ i) T b D)) l (𝓝 1)) ∧
          ∀ η : ℝ, 0 < η → Tendsto (fun i => (initialEnsemble h 0 (δ i)).real
            {z | ∃ a, (a = slowScore ∨ a = fastScore) ∧
              η*ε i ≤ |speedReading a (δ i) T z|}) l (𝓝 0) := by
  obtain ⟨T,r,A,B,c,C,p⟩ := paperCloudExists hp
  choose! g hg using p.mild
  refine ⟨T,r,A,B,c,C,p,g,hg,?_⟩
  intro ι l δ ε hj
  apply p.twoScores hp hj (g := fun i => g (ε i))
  filter_upwards [hj.2.1.eventually (Ioc_mem_nhdsGT p.radius.1)] with i he
  exact hg _ he
end P23081
