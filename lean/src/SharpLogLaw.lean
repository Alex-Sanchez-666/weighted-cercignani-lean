import LexLog
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure SharpLaw (d : ℕ) (b : ℝ → ℝ) (ν j : ℝ) : Prop extends Angular d b where
  regimes : (ν = 0 ∧ j = 0 ∧ IsFiniteMeasure (beta d b)) ∨
    (PowerAngular d b ν ∧ j = if ν = 0 then 1 else 0)

variable {b : ℝ → ℝ} {ν j : ℝ}

lemma SharpLaw.log_nonneg (h : SharpLaw d b ν j) : 0 ≤ j := by
  rcases h.regimes with ⟨_,rfl,_⟩|⟨_,rfl⟩
  · exact le_rfl
  split <;> norm_num

lemma powLog_zero (q : ℝ) : powLog q 0 = power q := by
  funext x; simp [powLog,power]

lemma SharpLaw.value (h : SharpLaw d b ν j) (γ : ℝ) :
    Comparable (A (beta d b) γ) (powLog (γ+ν) j) := by
  have ha := (h.profiles γ).1
  have hi : Comparable (A (beta d b) γ) (ramp γ (H (beta d b))) :=
    ⟨ha.shift_cmp.2,ha.shift_cmp.1⟩
  apply hi.chain
  rcases h.regimes with ⟨rfl,rfl,hf⟩|⟨hh,rfl⟩
  · rw [powLog_zero]
    exact ((finite_count h.second h.nonzero).ramp γ).chain (ramp_power _ _)
  rcases hh.range.1.eq_or_lt with he|he
  · subst ν
    simp only [if_true,add_zero]
    rw [show powLog γ 1 = ramp γ log by funext x; simp [powLog,ramp]]
    exact (count_at_zero hh).ramp γ
  rw [if_neg he.ne',powLog_zero]
  have ht := hh.measured he count_shape
  rw [count_value] at ht
  exact (ht.ramp γ).chain (ramp_power _ _)

end P23081.V3

