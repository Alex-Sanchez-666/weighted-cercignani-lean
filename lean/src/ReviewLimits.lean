import ReviewBest
open MeasureTheory Real Set Filter Topology InformationTheory
open scoped ContDiff
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

theorem PaperCloud.bestLimit (p : PaperCloud h T r A B c C) (hp : GasProfile h)
    (he : e ∈ Ioc 0 r) (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    Tendsto (fun d => (optimalCost h e d t).toReal - (optimalCost h e d 0).toReal)
      (𝓝[>] 0) (𝓝 (∫ s in Ioc 0 t, ∫ x, sphereD hardSection (f s x))) := by
  have hu := bridgeVanishes.const_mul (manyRate treeRadius (T*|budgetRate A|))
  rw [mul_zero] at hu
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [p.paperBest hp] with d hd
  rw [Real.dist_eq]
  exact ((hd _ he _ hw).2.2 _ ht).2

theorem PaperCloud.ordinaryLimit (p : PaperCloud h T r A B c C)
    {ι : Type} {l : Filter ι} {δ ε τ : ι → ℝ} {s : ι → ℕ} {g : ι → GasField}
    (hd : Tendsto δ l (𝓝[>] 0))
    (hu : ∀ᶠ i in l, ε i ∈ Ioc 0 r ∧ CloudWindow h T (ε i) A B (g i) ∧
      τ i ∈ Icc 0 T ∧ 1 ≤ s i ∧ (s i:ℝ) ≤ |log (δ i)|) :
    Tendsto (fun i =>
      let P := (initialEnsemble h (ε i) (δ i)).map (fun z => evolve (δ i) z (τ i))
      eventTV (ordinaryLaw P (s i)) (sample
        (profileLaw (normalizedOne (firstSeries (g i) (δ i) (τ i)))) (s i))) l (𝓝 0) := by
  have hq := half_pos diameterPowerRange.1
  have hv : Tendsto (fun d : ℝ => d^(diameterPower/2)) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt,zero_rpow hq.ne'] using
      (Real.continuous_rpow_const hq.le).continuousWithinAt (x := 0) (s := Ioi 0)
  have hh := ((hv.add bridgeVanishes).const_mul (ordinaryRate 1)).comp hd
  rw [add_zero,mul_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards with i
    exact Real.iSup_nonneg fun _ => abs_nonneg _
  filter_upwards [hu,hd.eventually p.uniform] with i hi hj
  obtain ⟨he,hw,ht,hs,hl⟩ := hi
  have h1 := (hj.2.2.2 _ he _ hw).2.2.2 _ ht
  have h2 := (h1.2.2.2.2.2 _ hs hl).2.2.2
  refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) ?_)
  · unfold bridgeScale
    rw [mul_comm (δ i ^ diameterPower)]
    have := hj.1.1
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  unfold ordinaryRate
  positivity
end P23081
