import OrderedMoment
open MeasureTheory Real Set Filter
namespace P23081
variable {s n : ℕ}

theorem markedPosition (k : Fin (s+1)) (f : Fin (n+1) → ℝ) :
    (∑ e : Fin (s+1) ↪ Fin (n+1), f (e k)) = n.descFactorial s * ∑ i, f i := by
  have he := positionSum k (0 : Fin (n+1)) (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
    Nat.succ_descFactorial_succ,nsmul_eq_mul,mul_one,Nat.cast_mul] at he
  rw [mul_comm] at he
  rw [positionSum k 0 f,← mul_right_cancel₀ (by positivity : ((n+1:ℕ):ℝ) ≠ 0) he]

theorem markedTuple (s n : ℕ) (t : ℝ) (z : Sector (n+1)) :
    cloudTupleWeight (s+1) t ⟨n+1,z⟩ =
    ((s+1:ℕ):ℝ) * (n.descFactorial s * particleSum (gasWeight t) ⟨n+1,z⟩) := by
  let f := fun i => gasWeight t (z.1 i,z.2 i)
  change (∑ e : Fin (s+1) ↪ Fin (n+1), ∑ k, f (e k)) = _ * (_ * ∑ i, f i)
  rw [Finset.sum_comm]
  simp only [markedPosition,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem sliceUpper {a : ℝ} (ha : 0 < a) (d : ℝ) (n : ℕ) (y : R3) :
    sliceWeight a d n y ≤ ENNReal.ofReal (probN a d n) := by
  letI := hardFinite ha.le d
  rw [probN,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),hardCenters,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,freeCenters,Measure.smul_apply,
    smul_eq_mul,sliceWeight,mul_assoc]
  gcongr; exact fun _ hx => hx.1

theorem markedUpper {a : ℝ} (ha : 0 < a) (d : ℝ) (Q : Measure R3) [IsProbabilityMeasure Q]
    {u : GasState → ENNReal} (hu : Measurable u) (n : ℕ) :
    (∫⁻ z, markedSum u z ∂((hardCenters a d (n+1)).prod (sample Q (n+1))).map (Sigma.mk (n+1))) ≤
    ENNReal.ofReal a * (ENNReal.ofReal (probN a d n) * ∫⁻ y, u y ∂maxwellLaw.prod Q) := by
  have hg : Measurable (fun y => ∫⁻ v, u (y,v) ∂Q) := Measurable.lintegral_prod_right hu
  rw [markedSector Q ha hu,lintegral_prod _ hu.aemeasurable,
    ← lintegral_const_mul _ hg]
  gcongr
  exact sliceUpper ha d n _
end P23081
