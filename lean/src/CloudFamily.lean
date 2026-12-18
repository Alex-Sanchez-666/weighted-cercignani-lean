import ContinuousCloud
import ReviewBest
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {h : R3 → ℝ} {T r A B c C : ℝ} {g : ℝ → GasField}

/-- Select the kinetic solutions before any diameter, time or sample size.
    The fields are derived together by common_family. -/
structure SelectedCloud (h : R3 → ℝ) (T r A B c C : ℝ) (g : ℝ → GasField) : Prop where
  profile : GasProfile h
  short : T ≤ treeWindow
  base : PaperCloud h T r A B c C
  solution : ∀ e ∈ Ioc 0 r, CloudWindow h T e A B (g e) ∧
    gasBudget (g e) T ∈ Icc (c*e^2) (C*e^2)

theorem common_family (hp : GasProfile h) :
    ∃ T r A B c C g, SelectedCloud h T r A B c C g := by
  obtain ⟨T,r,A,B,c,C,ht,p⟩ := sampling_window hp
  have he (e : ℝ) : ∃ f, e ∈ Ioc 0 r → CloudWindow h T e A B f ∧
      gasBudget f T ∈ Icc (c*e^2) (C*e^2) := by
    by_cases he : e ∈ Ioc 0 r
    · obtain ⟨f,hf⟩ := p.mild e he
      exact ⟨f,fun _ => hf⟩
    exact ⟨freeCloud,fun hu => (he hu).elim⟩
  choose g hg using he
  exact ⟨T,r,A,B,c,C,g,hp,ht,p,hg⟩

theorem paper_family : ∃ h T r A B c C g, SelectedCloud h T r A B c C g :=
  gasProfileExists.imp fun _ hp => common_family hp

theorem SelectedCloud.regular (z : SelectedCloud h T r A B c C g)
    {e : ℝ} (he : e ∈ Ioc 0 r) :
    Continuous (onFlight T (g e)) ∧
    (∀ t ∈ Icc 0 T, ∀ x v, 0 < g e t x v) ∧
    cloudEntropy (g e) T ∈ Icc (ENNReal.ofReal (c*e^2)) (ENNReal.ofReal (C*e^2)) := by
  obtain ⟨hw,hb⟩ := z.solution e he
  refine ⟨continuous_cloud hw.time z.profile hw.small hw.mild,
    fun _ ht => hw.mild.strictPos hw.time hw.small ht,?_⟩
  unfold cloudEntropy
  rw [← cloud_budget hw (right_mem_Icc.mpr hw.time.pos.le)]
  exact ⟨ENNReal.ofReal_le_ofReal hb.1,ENNReal.ofReal_le_ofReal hb.2⟩

theorem SelectedCloud.readings (z : SelectedCloud h T r A B c C g) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ e ∈ Ioc 0 r, ∀ t ∈ Icc 0 T,
      ∀ (a : R3 → ℝ) (K : ℝ), Measurable a → (∀ v, |a v| ≤ K) →
        (∫ y, |empiricalVelocity δ a y - signal (g e t) t a|^2
          ∂(initialEnsemble h e δ).map (fun y => evolve δ y t)) ≤
          (9+4*ballCap)*K^2*δ^diameterPower := by
  filter_upwards [z.base.uniform] with δ hd
  intro e he t ht a K ha hK
  have hw := (z.solution e he).1
  exact hw.powerMSE z.profile ht hd.1 (hd.2.2.2 e he _ hw).1 hd.2.1 ha hK

end P23081.V3

