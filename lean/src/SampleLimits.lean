import UniformSampling
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open InformationTheory

variable {h : R3 → ℝ} {T r A B c C : ℝ}

theorem sampling_limits (hT : T ≤ treeWindow)
    (p : PaperCloud h T r A B c C) (hp : GasProfile h)
    {ι : Type} {l : Filter ι} {δ ε τ : ι → ℝ} {s : ι → ℕ} {g : ι → GasField}
    (hd : Tendsto δ l (𝓝[>] 0))
    (hu : ∀ᶠ i in l, ε i ∈ Ioc 0 r ∧ CloudWindow h T (ε i) A B (g i) ∧
      τ i ∈ Icc 0 T ∧ 1 ≤ s i ∧ (s i:ℝ) ≤ |log (δ i)|) :
    let U := fun i =>
      ordinaryLaw ((initialEnsemble h (ε i) (δ i)).map (fun z => evolve (δ i) z (τ i))) (s i)
    Tendsto (fun i => klDiv (U i) (sample (profileLaw (gasSection (g i) (τ i))) (s i))) l (𝓝 0) ∧
      Tendsto (fun i => sampleInf (U i)) l (𝓝 0) ∧
      Tendsto (fun i => eventTV (U i)
        (sample (profileLaw (normalizedOne (firstSeries (g i) (δ i) (τ i)))) (s i))) l (𝓝 0) := by
  intro U
  have he : drawEx diameterPower = diameterPower := by norm_num [drawEx,diameterPower]
  have hk := (ENNReal.continuous_ofReal.tendsto _).comp
    ((bridgeVanishes.const_mul drawKLRate).comp hd)
  rw [mul_zero,ENNReal.ofReal_zero] at hk
  have ha : ∀ᶠ i in l, OrdinaryBounds h (g i) (ε i) (δ i) (τ i) (s i) := by
    filter_upwards [hd.eventually (uniform_ordinary hT p hp),hu] with i hi hh
    exact hi _ hh.1 _ hh.2.1 _ hh.2.2.1 _ hh.2.2.2.1 hh.2.2.2.2
  refine ⟨?_,?_,p.ordinaryLimit hd hu⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk
      (Eventually.of_forall (fun _ => zero_le _)) ?_
    filter_upwards [ha] with i hi
    simpa only [comp_apply,he,U] using hi.2.2.2.2.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk
    (Eventually.of_forall (fun _ => zero_le _)) ?_
  filter_upwards [ha] with i hi
  simpa only [comp_apply,he,U] using hi.2.2.2.1.trans hi.2.2.2.2.1

end P23081.V3

