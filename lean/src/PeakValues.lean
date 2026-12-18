import PeakProfile
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def peakS (d n : ℕ) := peakR n ^ (1+(peakQ d)⁻¹)
def peakD (n : ℕ) := peakR n ^ 2

lemma peakD_ge (n : ℕ) : peakR n ≤ peakD n := by
  unfold peakD
  nlinarith [peakR_gt n]

lemma peakS_range (d n : ℕ) : peakR n ≤ peakS d n ∧ peakS d n ≤ peakD n := by
  have h := (peakR_gt n).le
  have hq := peakQ_pos d
  have hq' : 1 ≤ peakQ d := by unfold peakQ; linarith [show (0:ℝ) ≤ d by positivity]
  constructor
  · exact Real.self_le_rpow_of_one_le h (by have := inv_pos.mpr hq; linarith)
  rw [peakD,← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le h (by linarith [inv_le_one_of_one_le₀ hq'])

lemma peak_values (d n : ℕ) :
    peakEnv d (peakR n) = 1 ∧ peakEnv d (peakS d n) = (peakR n)⁻¹ ∧
    peakEnv d (peakD n) = (peakR n)^(-peakQ d) := by
  have h := peakR_pos n
  have hq := peakQ_pos d
  rw [peak_between d n le_rfl (peakD_ge n),div_self h.ne',Real.one_rpow,
    peak_between d n (peakS_range d n).1 (peakS_range d n).2,
    peak_between d n (peakD_ge n) le_rfl]
  refine ⟨rfl,?_,?_⟩
  · rw [peakS,Real.rpow_add h,Real.rpow_one,show peakR n / (peakR n * peakR n ^ (peakQ d)⁻¹) = (peakR n ^ (peakQ d)⁻¹)⁻¹ by field_simp,
      Real.inv_rpow (by positivity),
      ← Real.rpow_mul h.le,inv_mul_cancel₀ hq.ne',Real.rpow_one]
  rw [peakD,show peakR n / peakR n ^ 2 = (peakR n)⁻¹ by field_simp,
    Real.inv_rpow h.le,Real.rpow_neg h.le]

lemma peakS_out (d : ℕ) : Tendsto (peakS d) atTop atTop :=
  tendsto_atTop_mono (fun n => (peakS_range d n).1) peakR_out

lemma peakD_out : Tendsto peakD atTop atTop :=
  tendsto_atTop_mono peakD_ge peakR_out
end P23081.V3

