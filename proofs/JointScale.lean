import ScoreComparison
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

variable {ι : Type} {l : Filter ι} {δ ε : ι → ℝ}

def JointScale (l : Filter ι) (δ ε : ι → ℝ) :=
  Tendsto δ l (𝓝[>] 0) ∧ Tendsto ε l (𝓝[>] 0) ∧
  Tendsto (fun i => bridgeScale (δ i) diameterPower/(ε i)^2) l (𝓝 0)

theorem JointScale.noise (hj : JointScale l δ ε) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i => 2*((9+4*ballCap)*3^2*(δ i)^diameterPower/(η*ε i)^2)) l (𝓝 0) := by
  have ht : Tendsto (fun i => (δ i)^diameterPower/(ε i)^2) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hj.2.2
    · filter_upwards [hj.1.eventually self_mem_nhdsWithin] with i hi
      have : 0 < δ i := hi
      positivity
    filter_upwards [hj.1.eventually self_mem_nhdsWithin] with i hi
    have : 0 < δ i := hi
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    unfold bridgeScale
    exact le_mul_of_one_le_right (by positivity) (by simp)
  have hu := ht.const_mul (2*((9+4*ballCap)*3^2)/η^2)
  rw [mul_zero] at hu
  refine hu.congr' (Eventually.of_forall fun i => ?_)
  dsimp
  rw [mul_pow]
  ring

theorem JointScale.small (hj : JointScale l δ ε) (hc : 0 < c) :
    ∀ᶠ i in l, 2*logTestConst*bridgeScale (δ i) diameterPower ≤ c/2*(ε i)^2 := by
  have hu := hj.2.2.const_mul (2*logTestConst)
  rw [mul_zero] at hu
  filter_upwards [hj.2.1.eventually self_mem_nhdsWithin,hu.eventually (gt_mem_nhds (half_pos hc))]
    with i hi hi'
  have : 0 < ε i := hi
  rw [← div_le_iff₀ (by positivity : 0 < (ε i)^2),mul_div_assoc]
  exact le_of_lt hi'
end P23081
