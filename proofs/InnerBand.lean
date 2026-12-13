import AnnVolume
open MeasureTheory Real Set Metric
namespace P23081

noncomputable def coreBand (R : ℝ) := band R (1/4) (3/4)

theorem coreOne {R : ℝ} {x : R3} (hx : x ∈ coreBand R) :
    shell plateau R x = 1 := by
  obtain ⟨h,g⟩ := (memBand (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 < 3/4) (R := R) x).mp hx
  apply plateau.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq,abs_le]
  change -(1/4:ℝ) ≤ _ ∧ _ ≤ 1/4
  constructor <;> linarith

theorem coreSize {R : ℝ} (hr : 1 ≤ R) :
    0 < volume.real (coreBand R) ∧ volume.real (ann R) ≤ 8 * volume.real (coreBand R) := by
  have h := (bandVolume hr (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1:ℝ)/4 < 3/4) (by norm_num)).1
  rw [annBand,coreBand]
  constructor
  · exact lt_of_lt_of_le (by have : 0 < R := by linarith
                             norm_num
                             positivity) h
  · linarith [(bandVolume hr le_rfl zero_lt_one le_rfl).2]
end P23081
