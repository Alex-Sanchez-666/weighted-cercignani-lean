import PeakCost
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {F L : ℝ → ℝ}

lemma AngularRate.probe (h : AngularRate F L) (hc : Continuous F) :
    PeakProbe (fun r θ => F (r*θ)) L := by
  refine ⟨fun _ _ => by fun_prop,h.pos,fun _ _ _ _ => h.nonneg _,h.high,h.floor,?_⟩
  intro r hr θ ht
  have ha := ht.2.1
  have hb := ht.2.2
  have hs : 1/4 ≤ countKick (r*θ) := le_min (by norm_num) (by nlinarith)
  constructor
  · linarith [h.lower (r*θ)]
  exact (h.upper _).trans (by nlinarith)

lemma peak_unit : PeakProbe unitCost (fun _ => 1) := by
  have he : unitCost = fun r θ => countKick (r*θ) := by
    ext r θ; rw [unitCost,countKick,mul_pow]
  rw [he]
  exact count_rate.probe (by unfold countKick; fun_prop)

lemma peak_log : PeakProbe logCost logRate := by
  have he : logCost = fun r θ => logKick (r*θ) := by
    ext r θ; rw [logCost,logKick,mul_pow]
  rw [he]
  exact log_rate.probe (by
    unfold logKick
    exact Continuous.log (by fun_prop) (fun x => by positivity))

lemma peak_moment : PeakProbe (momentCost 1) id := by
  refine ⟨fun _ _ => by unfold momentCost; fun_prop,
    fun _ hr => zero_lt_one.trans_le hr,?_,⟨1,zero_lt_one,?_⟩,?_,?_⟩
  · intro r hr θ ht; rw [momentCost,Real.rpow_one]; exact le_min (zero_le_one.trans hr) (by positivity)
  · intro r hr θ ht; rw [momentCost,Real.rpow_one,one_mul]; exact min_le_left _ _
  · intro r hr θ ht
    rw [id,momentCost,Real.rpow_one]
    have hh := ht.1
    have hi : r/2 ≤ r*θ := by linarith [mul_le_mul_of_nonneg_left hh.le (zero_le_one.trans hr)]
    rw [← mul_pow]
    rcases le_total r ((r*θ)^2) with h|h
    · rw [min_eq_left h]; linarith
    rw [min_eq_right h]; nlinarith
  intro r hr θ ht
  rw [momentCost,Real.rpow_one,← mul_pow]
  have ha := ht.2.1
  have hb := ht.2.2
  exact ⟨le_min (by linarith) (by nlinarith),min_le_of_right_le (by nlinarith)⟩
end P23081.V3

