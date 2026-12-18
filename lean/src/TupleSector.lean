import MarkedTuple
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def sectorLaw (d : ℝ) (Q : Measure R3) (n : ℕ) : Measure Cloud :=
  ((hardCenters (d^2)⁻¹ d n).prod (sample Q n)).map (Sigma.mk n)

noncomputable def weightedMark (d : ℝ) (s : ℕ) (z : Cloud) :=
  ENNReal.ofReal ((d^2)^s * cloudTupleWeight s 0 z)

theorem markMeas (d : ℝ) (s : ℕ) : Measurable (weightedMark d s) := by
  apply cloudMeas
  intro n
  apply Measurable.ennreal_ofReal
  apply Measurable.const_mul
  refine Finset.measurable_fun_sum (f := fun (i : Fin s ↪ Fin n) (z : Sector n) => tupleWeight 0 (picked i z)) Finset.univ ?_
  intro i _
  exact (tupleWeightMeas s 0).comp (show Measurable (picked i) by unfold picked; fun_prop)

theorem markedSectorEq (d : ℝ) (Q : Measure R3) (s n : ℕ) :
    (∫⁻ z, weightedMark d (s+1) z ∂sectorLaw d Q (n+1)) =
    ENNReal.ofReal ((d^2)^(s+1)*((s+1:ℕ):ℝ)*n.descFactorial s) *
    ∫⁻ z, markedSum (fun x => ENNReal.ofReal (gasWeight 0 x)) z ∂sectorLaw d Q (n+1) := by
  have hm := markedMeas (weightMeas 0).ennreal_ofReal
  rw [← lintegral_const_mul _ hm,sectorLaw,lintegral_map (markMeas d _) (sectorMeas _),
    lintegral_map (measurable_const.mul hm) (sectorMeas _)]
  apply lintegral_congr
  intro z
  have hh : markedSum (fun x => ENNReal.ofReal (gasWeight 0 x)) ⟨n+1,z⟩ =
      ENNReal.ofReal (particleSum (gasWeight 0) ⟨n+1,z⟩) :=
    (ENNReal.ofReal_sum_of_nonneg (fun i _ => zero_le_one.trans (weightOne 0 (z.1 i,z.2 i)))).symm
  rw [weightedMark,markedTuple,hh,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem markedSectorBound {d : ℝ} (hd : 0 < d) (Q : Measure R3) [IsProbabilityMeasure Q] (s n : ℕ) :
    (∫⁻ z, weightedMark d (s+1) z ∂sectorLaw d Q (n+1)) ≤
    ENNReal.ofReal (countTerm d s (fun _ => 1) n) *
    (ENNReal.ofReal ((s+1:ℕ):ℝ) * ∫⁻ x, ENNReal.ofReal (gasWeight 0 x) ∂maxwellLaw.prod Q) := by
  rw [markedSectorEq]
  have ha : 0 < (d^2)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left (markedUpper ha d Q (weightMeas 0).ennreal_ofReal n)
    (zero_le _)).trans ?_
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),countTerm,← ENNReal.ofReal_mul
      (mul_nonneg (probNnonneg _ _ _) (mul_nonneg (tupleCountNonneg _ _ _) zero_le_one))]
  apply le_of_eq
  congr 2
  unfold tupleCount
  rw [pow_succ]
  field_simp
end P23081
