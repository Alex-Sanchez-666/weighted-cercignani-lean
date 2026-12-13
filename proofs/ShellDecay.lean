import ShellEnergy
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem shellCompare {R k q : ℝ} (hr : 1 ≤ R) (hk : k < q) :
    energy k (shell plateau R) ≤ R ^ (-(q-k)) * energy q (shell plateau R) := by
  have hp : 0 < R := by linarith
  have hi := energyIntCompact (shellSmooth plateauSmooth R).continuous (shellCompact plateauSupport R)
  unfold energy
  rw [← integral_const_mul]
  apply integral_mono (hi k) ((hi q).const_mul _)
  intro x
  dsimp only
  by_cases h : shell plateau R x = 0
  · simp [h]
  have hx : x ∈ ann R := plateauSupport h
  have hs : R ≤ speed x := by unfold speed; nlinarith [hx.1,norm_nonneg x]
  have he := Real.rpow_le_rpow_of_nonpos hp hs (show -(q-k) ≤ 0 by linarith)
  calc
    _ = speed x ^ (-(q-k)) * (M x * speed x ^ q * shell plateau R x ^ 2) := by
      conv_lhs => rw [show k = -(q-k)+q by ring]
      rw [Real.rpow_add (speed_pos x)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by have := speed_pos x; have := Mpos x; positivity)

theorem shellDecay {K : Kernel} {ν q : ℝ} (ha : AngularGrowth K ν) (hn : 0 ≤ ν)
    (hq : K.γ + ν < q) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, quadraticForm K (shell plateau R) < δ * energy q (shell plateau R) := by
  obtain ⟨C,hC,h⟩ := shellBoundIntegral ha hn plateauSmooth plateauSupport
  let k := K.γ + ν
  let B := 8 * (exp 1 * (2:ℝ)^|k|)
  have hb : 0 < B := by unfold B; positivity
  have he : Tendsto (fun R : ℝ => C * B * R ^ (-(q-k))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).const_mul (C*B)
  filter_upwards [eventually_ge_atTop (1:ℝ),he.eventually (gt_mem_nhds hd)] with R hr hu
  refine lt_of_le_of_lt ((h R).trans (mul_le_mul_of_nonneg_left (shellMass hr k) hC.le)) ?_
  rw [← mul_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (shellCompare hr hq) (mul_pos hC hb).le) ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right hu (shellEnergyPos hr q)
end P23081
