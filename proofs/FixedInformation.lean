import TwoScores
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

theorem bridgeVanishes : Tendsto (fun d => bridgeScale d diameterPower) (𝓝[>] 0) (𝓝 0) := by
  have hq := diameterPowerRange.1
  have ht : Tendsto (fun d : ℝ => d^diameterPower) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt,zero_rpow hq.ne'] using
      (Real.continuous_rpow_const hq.le).continuousWithinAt
        (x := 0) (s := Ioi 0)
  have hu := ht.add (tendsto_log_mul_rpow_nhdsGT_zero hq).abs
  rw [abs_zero,add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have : 0 < d := hd
  simp only [bridgeScale,abs_mul,abs_of_nonneg (show 0 ≤ d^diameterPower by positivity)]
  ring

theorem PaperCloud.fixedInformation (p : PaperCloud h T r A B c C) (he : e ∈ Ioc 0 r) :
    ∃ f, CloudWindow h T e A B f ∧ gasBudget f T ∈ Icc (c*e^2) (C*e^2) ∧
    Tendsto (fun d => informationRise h f e d T) (𝓝[>] 0) (𝓝 (gasBudget f T)) := by
  obtain ⟨f,hf,hb⟩ := p.mild _ he
  refine ⟨f,hf,hb,?_⟩
  have hu := bridgeVanishes.const_mul (2*logTestConst)
  rw [mul_zero] at hu
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [p.uniform] with d hd
  rw [Real.dist_eq]
  exact (hd.2.2.2 _ he f hf).2.1.2.2 T (right_mem_Icc.mpr p.time.pos.le)
end P23081
