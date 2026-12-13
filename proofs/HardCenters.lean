import CloudFourier
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def allowed (d : ℝ) (n : ℕ) : Set (Fin n → R3) :=
  {x | ∀ i j, i ≠ j → d < ‖x i - x j‖}

theorem allowedMeas (d : ℝ) (n : ℕ) : MeasurableSet (allowed d n) := by
  simp only [allowed,setOf_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_lt measurable_const (by fun_prop)

noncomputable def poissonWeight (a : ℝ) (n : ℕ) :=
  ENNReal.ofReal (exp (-a) * (a^n / (n.factorial:ℝ)))

theorem poissonSum {a : ℝ} (ha : 0 ≤ a) : ∑' n, poissonWeight a n = 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ℝ a).mul_left (exp (-a))
  unfold poissonWeight
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable,h.tsum_eq,
    ← Real.exp_eq_exp_ℝ,← Real.exp_add,neg_add_cancel,Real.exp_zero,ENNReal.ofReal_one]

noncomputable def freeCenters (a : ℝ) : Centers :=
  fun n => poissonWeight a n • sample maxwellLaw n

noncomputable def accept (a d : ℝ) := ∑' n, freeCenters a n (allowed d n)

theorem acceptBounds {a : ℝ} (ha : 0 ≤ a) (d : ℝ) : 0 < accept a d ∧ accept a d ≤ 1 := by
  constructor
  · refine lt_of_lt_of_le ?_ (ENNReal.le_tsum (f := fun n => freeCenters a n (allowed d n)) 0)
    have he : allowed d 0 = univ := by
      ext x
      exact iff_of_true (fun i => Fin.elim0 i) (mem_univ _)
    simp [he,freeCenters,poissonWeight,exp_pos]
  · rw [← poissonSum ha]
    apply ENNReal.tsum_le_tsum
    intro n
    apply le_trans (measure_mono (μ := freeCenters a n) (subset_univ _))
    simp [freeCenters]

noncomputable def hardCenters (a d : ℝ) : Centers :=
  fun n => (accept a d)⁻¹ • (freeCenters a n).restrict (allowed d n)

theorem hardNormalized {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    (∑' n, hardCenters a d n univ) = 1 := by
  simp only [hardCenters,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.tsum_mul_left]
  exact ENNReal.inv_mul_cancel (acceptBounds ha d).1.ne'
    ((acceptBounds ha d).2.trans_lt ENNReal.one_lt_top).ne
end P23081
