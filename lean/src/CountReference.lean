import ThirdCount
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def poissonProb (a : ℝ) (n : ℕ) := (poissonWeight a n).toReal
noncomputable def countLaw (a d : ℝ) := densityLaw Measure.count (probN a d)
noncomputable def poissonLaw (a : ℝ) := densityLaw Measure.count (poissonProb a)

theorem poissonProbPos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < poissonProb a n := by
  rw [poissonProb,poissonWeight,ENNReal.toReal_ofReal (by positivity)]
  positivity

theorem poissonProbSum {a : ℝ} (ha : 0 ≤ a) : HasSum (poissonProb a) 1 := by
  have he := (NormedSpace.expSeries_div_hasSum_exp ℝ a).mul_left (exp (-a))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,neg_add_cancel,exp_zero] at he
  have hh : poissonProb a = fun n => exp (-a)*(a^n/(n.factorial:ℝ)) := by
    funext n
    exact ENNReal.toReal_ofReal (by positivity)
  rw [hh]
  exact he

theorem countIntegral {g : ℕ → ℝ} (hg : Summable g) :
    Integrable g Measure.count ∧ (∫ n, g n ∂Measure.count) = ∑' n, g n := by
  have hi := integrable_count_iff.mpr hg.norm
  exact ⟨hi,by rw [integral_countable' hi]; simp [Measure.real]⟩

theorem countProbability {a : ℝ} (ha : 0 ≤ a) (d : ℝ) : IsProbabilityMeasure (countLaw a d) := by
  obtain ⟨hi,he⟩ := countIntegral (probNSummable ha d)
  exact densityProbability (probNnonneg _ _) hi (he.trans (probNSum ha d))

theorem poissonProbability {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (poissonLaw a) := by
  obtain ⟨hi,he⟩ := countIntegral (poissonProbSum ha.le).summable
  exact densityProbability (fun n => (poissonProbPos ha n).le) hi (he.trans (poissonProbSum ha.le).tsum_eq)

theorem sectorCountMeas : Measurable (Sigma.fst : Cloud → ℕ) :=
  cloudMeas fun n => measurable_const

theorem countProjection (P : Measure R3) [IsProbabilityMeasure P] {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    (ensemble (hardCenters a d) P).map Sigma.fst = countLaw a d := by
  haveI := hardFinite ha d
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply sectorCountMeas (measurableSet_singleton n),ensemble,
    Measure.sum_apply _ (sectorCountMeas (measurableSet_singleton n)),countLaw,densityLaw,
    withDensity_apply _ (measurableSet_singleton n),lintegral_singleton,Measure.count_singleton,mul_one,
    probN,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),tsum_eq_single n]
  · rw [Measure.map_apply (sectorMeas n) (sectorCountMeas (measurableSet_singleton n))]
    have he : (Sigma.mk n : Sector n → Cloud) ⁻¹' (Sigma.fst ⁻¹' {n}) = univ := by ext; simp
    rw [he,← univ_prod_univ,Measure.prod_prod,show sample P n univ = 1 from measure_univ,mul_one]
  intro m hm
  rw [Measure.map_apply (sectorMeas m) (sectorCountMeas (measurableSet_singleton n))]
  have he : (Sigma.mk m : Sector m → Cloud) ⁻¹' (Sigma.fst ⁻¹' {n}) = ∅ := by ext; simp [hm]
  rw [he,measure_empty]
end P23081
