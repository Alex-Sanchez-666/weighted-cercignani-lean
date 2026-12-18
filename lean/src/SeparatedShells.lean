import WpEnergy
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def peakR (n : ℕ) : ℝ := 2 ^ (4^(n+1) : ℕ)
def peakQ (d : ℕ) : ℝ := (d:ℝ)+4
def peakTent (d n : ℕ) (r : ℝ) := (min (r/peakR n) (peakR n/r))^(peakQ d)
def peakEnv (d : ℕ) (r : ℝ) := ⨆ n : ℕ, peakTent d n r

variable {r : ℝ}

lemma peakR_gt (n : ℕ) : 1 < peakR n :=
  one_lt_pow₀ (by norm_num) (by positivity)

lemma peakR_pos (n : ℕ) : 0 < peakR n := zero_lt_one.trans (peakR_gt n)
lemma peakQ_pos (d : ℕ) : 0 < peakQ d := by unfold peakQ; positivity

lemma peakR_succ (n : ℕ) : peakR (n+1) = peakR n ^ 4 := by
  rw [peakR,peakR,pow_succ 4 (n+1),pow_mul]

lemma peakR_incr : StrictMono peakR := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [peakR_succ]
  exact (lt_self_pow₀ (peakR_gt n) (by norm_num : (1:ℕ)<4))

lemma peakR_out : Tendsto peakR atTop atTop := by
  let g : ℕ → ℕ := fun n => 4^(n+1)
  have hg : Tendsto g atTop atTop := by
    have ht : StrictMono g := by
      intro a b h
      exact pow_lt_pow_right₀ (by norm_num : (1:ℕ) < 4) (Nat.add_lt_add_right h 1)
    exact ht.tendsto_atTop
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp hg

lemma tent_bounds (d n : ℕ) (hr : 0 < r) :
    0 < peakTent d n r ∧ peakTent d n r ≤ 1 := by
  have hp := peakR_pos n
  unfold peakTent
  refine ⟨by positivity,Real.rpow_le_one (by positivity) ?_ (peakQ_pos d).le⟩
  rcases le_total r (peakR n) with h|h
  · exact min_le_of_left_le ((div_le_one hp).mpr h)
  exact min_le_of_right_le ((div_le_one hr).mpr h)

lemma tent_le (d n : ℕ) (hr : 0 < r) : peakTent d n r ≤ peakEnv d r :=
  le_ciSup (show BddAbove (range fun n => peakTent d n r) from
    ⟨1,forall_mem_range.mpr fun k => (tent_bounds d k hr).2⟩) n

lemma peak_bounds (d : ℕ) (hr : 0 < r) : 0 < peakEnv d r ∧ peakEnv d r ≤ 1 :=
  ⟨(tent_bounds d 0 hr).1.trans_le (tent_le d 0 hr),
    ciSup_le fun n => (tent_bounds d n hr).2⟩

lemma peak_meas (d : ℕ) : Measurable (peakEnv d) := by
  unfold peakEnv
  apply Measurable.iSup
  intro n; unfold peakTent; fun_prop
end P23081.V3

