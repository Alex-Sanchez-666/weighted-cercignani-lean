import PathCost
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d t : ℝ} {F : Cloud → Cloud}

theorem orderedIntegral (P : Measure Cloud) (d : ℝ) {u : GasTuple s → ℝ}
    (hm : Measurable u) (hn : ∀ x, 0 ≤ u x) :
    (∫⁻ y, ENNReal.ofReal (u y) ∂orderedMeasure P d s) =
    ∫⁻ z, ENNReal.ofReal ((d^2)^s * ∑ i : Fin s ↪ Fin z.1, u (picked i z.2)) ∂P := by
  rw [orderedMeasure,drawMeasure,Measure.lintegral_bind (drawMeas s).aemeasurable hm.ennreal_ofReal.aemeasurable,
    densityLaw,lintegral_withDensity_eq_lintegral_mul P (sampleWeightMeas d s).ennreal_ofReal
      (show Measurable (fun z => ∫⁻ y, ENNReal.ofReal (u y) ∂draw s z) from (Measure.measurable_lintegral hm.ennreal_ofReal).comp (drawMeas s))]
  apply lintegral_congr_ae
  filter_upwards with z
  simp only [Pi.mul_apply]
  rw [draw,lintegral_smul_measure,lintegral_sum_measure,tsum_fintype]
  simp_rw [lintegral_dirac]
  rw [smul_eq_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn _),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (sampleWeightNonneg d s z),sampleWeight,tupleCount]
  congr 1
  by_cases hl : s ≤ z.1
  · have hx : (z.1.descFactorial s : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hl).ne'
    field_simp
  · haveI : IsEmpty (Fin s ↪ Fin z.1) := Fintype.card_eq_zero_iff.mp (by
      rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)])
    simp

theorem orderedMoment {P : Measure Cloud} (hd : 0 ≤ d) (hf : Measurable F)
    (hs : ∀ᵐ z ∂P, ParticlePath d 0 z t (F z)) (s : ℕ) :
    (∫⁻ y, ENNReal.ofReal (tupleWeight t y) ∂orderedMeasure (P.map F) d s) ≤
    ∫⁻ y, ENNReal.ofReal (tupleWeight 0 y) ∂orderedMeasure P d s := by
  have hn (r : ℝ) (y : GasTuple s) := (Nat.cast_nonneg s (α := ℝ)).trans (tupleWeightLower y r)
  rw [orderedIntegral _ _ (tupleWeightMeas s t) (hn t),orderedIntegral _ _ (tupleWeightMeas s 0) (hn 0)]
  have hm : Measurable (cloudTupleWeight s t) := by
    apply cloudMeas
    intro n
    unfold cloudTupleWeight
    refine Finset.measurable_fun_sum (f := fun (i : Fin s ↪ Fin n) (z : Sector n) => tupleWeight t (picked i z)) Finset.univ ?_
    intro i _
    exact (tupleWeightMeas s t).comp (show Measurable (picked i) by unfold picked; fun_prop)
  unfold cloudTupleWeight at hm
  rw [lintegral_map (hm.const_mul ((d^2)^s)).ennreal_ofReal hf]
  exact lintegral_mono_ae (hs.mono fun z hz => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hz.tupleVirial hd s) (by positivity)))
end P23081
