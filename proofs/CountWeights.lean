import AvailableBounds
open MeasureTheory Real Set
namespace P23081
noncomputable def probN (a d : ℝ) (n : ℕ) := (hardCenters a d n).real univ
noncomputable def meanN (a d : ℝ) := ∑' n, probN a d n * (n:ℝ)
theorem probNnonneg (a d : ℝ) (n : ℕ) : 0 ≤ probN a d n := measureReal_nonneg

variable {a d : ℝ}

theorem probNSummable (ha : 0 ≤ a) (d : ℝ) : Summable (probN a d) :=
  ENNReal.summable_toReal (f := fun n => hardCenters a d n univ)
    (by rw [hardNormalized ha d]; exact ENNReal.one_ne_top)

theorem probNSum (ha : 0 ≤ a) (d : ℝ) : ∑' n, probN a d n = 1 := by
  letI := hardFinite ha d
  letI := cloudProb maxwellLaw (hardNormalized ha d)
  have h := ensembleIntegral (C := hardCenters a d) (Q := maxwellLaw)
    (F := fun _ => (1:ℝ)) measurable_const (integrable_const _)
  simpa [probN] using h.symm

theorem probNshift (ha : 0 ≤ a) (d : ℝ) (n : ℕ) :
    probN a d (n+1) * ((n+1:ℕ):ℝ) =
    a * (((accept a d)⁻¹).toReal * (poissonWeight a n).toReal * available d (n+1)) := by
  simp only [probN,Measure.real,hardCenters,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply_univ,freeCenters,ENNReal.toReal_mul,poissonWeight,available,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ exp (-a)*(a^n / (n.factorial:ℝ))),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ exp (-a)*(a^(n+1) / ((n+1).factorial:ℝ)))]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

theorem probNrec (ha : 0 ≤ a) (hd : 0 ≤ d) (n : ℕ) :
    a * probN a d n - (a * (excludedCoeff*d^3)) * (probN a d n * n) ≤
      probN a d (n+1) * ((n+1:ℕ):ℝ) ∧
    probN a d (n+1) * ((n+1:ℕ):ℝ) ≤ a * probN a d n := by
  rw [probNshift ha]
  let b := ((accept a d)⁻¹).toReal * (poissonWeight a n).toReal
  have hb : 0 ≤ b := by unfold b; positivity
  have he : probN a d n = b * available d n := by
    simp only [probN,Measure.real,hardCenters,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply_univ,freeCenters,ENNReal.toReal_mul,b,available,mul_assoc]
  rw [he]
  obtain ⟨hl,hu⟩ := availableBounds hd n
  constructor
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hb) ha)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hb) ha
end P23081
