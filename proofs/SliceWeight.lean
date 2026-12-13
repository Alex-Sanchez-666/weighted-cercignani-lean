import CenterSlice
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def sliceWeight (a d : ℝ) (n : ℕ) (y : R3) :=
  (accept a d)⁻¹ * poissonWeight a n * (sample maxwellLaw n) (openCenters d n y)

theorem sliceWeightMeas (a d : ℝ) (n : ℕ) : Measurable (sliceWeight a d n) :=
  measurable_const.mul (measurable_measure_prodMk_left (ν := sample maxwellLaw n) (openGraph d n))

theorem sliceWeightSum {a : ℝ} (ha : 0 < a) (d : ℝ) (y : R3) :
    ∑' n, sliceWeight a d n y = ENNReal.ofReal (insertionChance a d y) := by
  have hi (n : ℕ) : sliceWeight a d n y ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (acceptBounds ha.le d).1.ne')
      ENNReal.ofReal_ne_top) (measure_ne_top _ _)
  have he (n : ℕ) : (sliceWeight a d n y).toReal = probN a d n-sectorHit a d y n := by
    have hh : (sample maxwellLaw n).real (openCenters d n y) = available d n-hitProb d d y n :=
      measureReal_diff (fun _ hx => hx.1) (hitMeas _ _ _ _)
    rw [sliceWeight,ENNReal.toReal_mul,← Measure.real_def,hh,ENNReal.toReal_mul,ENNReal.toReal_inv]
    simp only [sectorHit,probN,Measure.real,hardCenters,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply_univ,freeCenters,ENNReal.toReal_mul,ENNReal.toReal_inv,available,
      poissonProb,mul_assoc,mul_sub]
  have hs := (probNSummable ha.le d).sub (sectorHitSum ha d y)
  have hn (n : ℕ) : 0 ≤ probN a d n-sectorHit a d y n := by rw [← he]; exact ENNReal.toReal_nonneg
  rw [insertionChance,← probNSum ha.le d,← (probNSummable ha.le d).tsum_sub (sectorHitSum ha d y),
    ENNReal.ofReal_tsum_of_nonneg hn hs]
  exact tsum_congr fun n => by rw [← he,ENNReal.ofReal_toReal (hi n)]

theorem poissonSucc {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ((n+1:ℕ):ENNReal)*poissonWeight a (n+1) = ENNReal.ofReal a*poissonWeight a n := by
  unfold poissonWeight
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul ha.le]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp
end P23081
