import DyadicLevels
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {A B γ : ℝ} {f : Density d}

lemma spike_count (ha : 1 < A) (hb : 1 < B) (hf : ∀ x, 0 ≤ f x) (x : Vel d) :
    spikeField γ f (A*B) x ≤ ENNReal.ofReal (log (A * B^2)) *
      ∑' j : ℕ, levelField γ f (A * B^j) x := by
  by_cases hx : A*B < f x
  swap
  · simp [spikeField,hx]
  obtain ⟨m,hm,hl⟩ := dyadic_cover ha hb hx
  let c := ENNReal.ofReal ((max 1 ‖x‖)^γ) * dens f x
  have hh : (m:ℝ≥0∞)*c ≤ ∑' j : ℕ, levelField γ f (A * B^j) x := by
    rw [← nsmul_eq_mul,← Finset.card_range m,← Finset.sum_const]
    exact le_trans (Finset.sum_le_sum (g:=fun j => levelField γ f (A * B^j) x) fun j hj => by
      dsimp only
      rw [levelField,indicator_of_mem (show x ∈ {v | A*B^j < f v} from
        hm _ (Finset.mem_range.mp hj))])
      (ENNReal.sum_le_tsum _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (zero_le _))
  rw [spikeField,indicator_of_mem (show x ∈ {v | A*B < f v} from hx),
    ENNReal.ofReal_mul (hf x)]
  have hu := ENNReal.ofReal_le_ofReal hl
  rw [mul_comm,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast] at hu
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (zero_le _))
    (zero_le _)).trans ?_
  unfold c dens
  exact le_of_eq (by ring)

lemma spike_cost_count (ha : 1 < A) (hb : 1 < B) (hf : ∀ x, 0 ≤ f x)
    (hm : Measurable f) (γ : ℝ) :
    spikeCost γ f (A*B) ≤ ENNReal.ofReal (log (A*B^2)) *
      ∑' j : ℕ, levelCost γ f (A * B^j) := by
  have hg (j : ℕ) : Measurable (levelField γ f (A*B^j)) := by
    apply Measurable.indicator _ (measurableSet_lt measurable_const hm)
    exact Measurable.mul (by fun_prop) (dens_meas hm)
  unfold levelCost
  rw [← lintegral_tsum (fun j => (hg j).aemeasurable),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (spike_count ha hb hf)

end P23081.V3

