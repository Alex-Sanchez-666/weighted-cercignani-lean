import CloudFamily
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {h : R3 → ℝ} {T r A B c C : ℝ} {g : ℝ → GasField}

variable {e δ t : ℝ} {f : GasField}

lemma snapshot_rise (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : δ ∈ Ioc 0 1) (hs : 2 ≤ |log δ|) (hc : PhysicalPower f T δ) :
    informationRise h f e δ t = snapshotCost h f e δ t - snapshotCost h f e δ 0 := by
  have h0 := hw.snapshotCostEq hp (left_mem_Icc.mpr hw.time.pos.le) hd hs hc
  rw [show (fun z => evolve δ z 0) = id from funext (evolveZero δ),Measure.map_id] at h0
  rw [informationRise,hw.snapshotCostEq hp ht hd hs hc,h0]

lemma budget_real (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    (cloudEntropy f t).toReal = gasBudget f t := by
  have hn : 0 ≤ gasBudget f t := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (hw.productionBound ⟨hy.1.le,hy.2.trans ht.2⟩).2.1
  rw [cloudEntropy,← cloud_budget hw ht,ENNReal.toReal_ofReal hn]

theorem SelectedCloud.defect (z : SelectedCloud h T r A B c C g) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ e ∈ Ioc 0 r,
      0 < snapshotCost h (g e) e δ 0 ∧
      |snapshotCost h (g e) e δ 0 - δ/(12*√π)| ≤ exclusionError*δ^2 ∧
      ∀ t ∈ Icc 0 T, |snapshotCost h (g e) e δ t - snapshotCost h (g e) e δ 0 -
        (cloudEntropy (g e) t).toReal| ≤ 2*logTestConst*bridgeScale δ diameterPower := by
  filter_upwards [z.base.paperDefect z.profile] with δ hd
  intro e he
  have hw := (z.solution e he).1
  obtain ⟨hp,h0,ht⟩ := hd e he _ hw
  refine ⟨hp,h0,fun t h => ?_⟩
  rw [budget_real hw h,hw.paperBudget]
  exact ht t h

theorem SelectedCloud.defect_limit (z : SelectedCloud h T r A B c C g) (he : e ∈ Ioc 0 r) :
    Tendsto (fun δ => snapshotCost h (g e) e δ T - snapshotCost h (g e) e δ 0)
      (𝓝[>] 0) (𝓝 (gasBudget (g e) T)) ∧
      gasBudget (g e) T ∈ Icc (c*e^2) (C*e^2) := by
  obtain ⟨hw,hb⟩ := z.solution e he
  have ht := right_mem_Icc.mpr z.base.time.pos.le
  refine ⟨?_,hb⟩
  have hu := bridgeVanishes.const_mul (2*logTestConst)
  rw [mul_zero] at hu
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [z.defect] with δ hd
  rw [Real.dist_eq,← budget_real hw ht]
  exact (hd e he).2.2 T ht

end P23081.V3

