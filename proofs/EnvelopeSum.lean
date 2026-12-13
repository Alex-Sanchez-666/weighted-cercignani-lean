import EnvelopeSlice
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t L a : ℝ} {f : GasField}

theorem poissonTilt (ha : 0 ≤ a) (hl : 0 < L) :
    (∑' n : ℕ, poissonWeight a n * ENNReal.ofReal (L^n)) =
      ENNReal.ofReal (exp (a*(L-1))) := by
  have he (n : ℕ) : poissonWeight a n * ENNReal.ofReal (L^n) =
      ENNReal.ofReal (exp (a*(L-1))) * poissonWeight (a*L) n := by
    unfold poissonWeight
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (exp_pos _).le,
      ← mul_assoc (exp _) (exp _),← exp_add,show a*(L-1)+ -(a*L) = -a by ring,mul_pow]
    congr 1
    ring
  simp_rw [he]
  rw [ENNReal.tsum_mul_left,poissonSum (mul_nonneg ha hl.le),mul_one]

noncomputable def envelopeFactor (d L : ℝ) :=
  exp ((d^2)⁻¹*(L-1)) * (accept (d^2)⁻¹ d).toReal⁻¹

theorem envelopeSum (hl : 0 < L) (s : ℕ) (x : GasTuple s) (d t : ℝ) :
    factorialSeries d (freeEnvelope d t L) x =
      ENNReal.ofReal (envelopeFactor d L * (L^s * tupleDensity freeCloud t x)) := by
  unfold factorialSeries
  simp_rw [envelopeSlice hl,← mul_assoc (poissonWeight _ _) (ENNReal.ofReal (L^_))]
  rw [ENNReal.tsum_mul_right,poissonTilt (by positivity) hl,envelopeFactor]
  symm
  rw [
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.toReal_inv,ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr
      (acceptBounds (by positivity) d).1.ne')]
  ring

theorem CloudWindow.seriesGaussian (hw : CloudWindow h T e A B f)
    (hd : 0 < d) (ht : 0 ≤ t) (hl : 0 < L) (hb : ∀ v, perturb h e v ≤ L) (s : ℕ) :
    ∀ᵐ x : GasTuple s, physicalSeries f d t x ≤
      envelopeFactor d L * (L^s * tupleDensity freeCloud t x) := by
  have ha := hw.movingEnvelope hd ht hl hb
  filter_upwards [ae_all_iff.mpr (fun n => sliceMonotone hd ha s n)] with x hx
  have hn : 0 ≤ tupleDensity freeCloud t x :=
    Finset.prod_nonneg fun i _ => (freePositive t (x i).1 (x i).2).le
  apply ENNReal.toReal_le_of_le_ofReal (by unfold envelopeFactor; positivity)
  rw [← envelopeSum hl s x d t]
  exact ENNReal.tsum_le_tsum fun n => mul_le_mul_left' (hx n) _
end P23081
