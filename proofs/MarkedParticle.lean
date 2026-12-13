import SliceWeight
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def markedSum (u : GasState → ENNReal) (z : Cloud) :=
  ∑ i : Fin z.1, u (z.2.1 i,z.2.2 i)
theorem markedMeas {u : GasState → ENNReal} (hu : Measurable u) : Measurable (markedSum u) := by
  apply cloudMeas
  intro n
  change Measurable (fun z : Sector n => ∑ i : Fin n, u (z.1 i,z.2 i))
  exact Finset.measurable_sum _ fun i _ => hu.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

variable {n : ℕ} {a d : ℝ} (Q : Measure R3) [IsProbabilityMeasure Q] {u : GasState → ENNReal}
theorem markedIntegral (i : Fin (n+1)) (hu : Measurable u) (a d : ℝ) :
    (∫⁻ z : Sector (n+1), u (z.1 i,z.2 i) ∂(hardCenters a d (n+1)).prod (sample Q (n+1))) =
    (accept a d)⁻¹ * poissonWeight a (n+1) *
    ∫⁻ y, (sample maxwellLaw n) (openCenters d n y)*(∫⁻ v, u (y,v) ∂Q) ∂maxwellLaw := by
  have hm : Measurable (fun z : Sector (n+1) => u (z.1 i,z.2 i)) := by fun_prop
  have hh (x : Fin (n+1) → R3) :
      (∫⁻ v, u (x i,v i) ∂sample Q (n+1)) = ∫⁻ v, u (x i,v) ∂Q :=
    (measurePreserving_eval (fun _ : Fin (n+1) => Q) i).lintegral_comp
      (hu.comp (measurable_const.prodMk measurable_id))
  have hg : Measurable (fun y => ∫⁻ v, u (y,v) ∂Q) := Measurable.lintegral_prod_right hu
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [hh]
  rw [hardCenters,freeCenters,Measure.restrict_smul,lintegral_smul_measure,lintegral_smul_measure,
    smul_eq_mul,smul_eq_mul,← mul_assoc,centerSlice d i hg]

theorem markedSector (ha : 0 < a) (hu : Measurable u) (d : ℝ) (n : ℕ) :
    (∫⁻ z, markedSum u z ∂((hardCenters a d (n+1)).prod (sample Q (n+1))).map (Sigma.mk (n+1))) =
      ENNReal.ofReal a * ∫⁻ y, sliceWeight a d n y*(∫⁻ v, u (y,v) ∂Q) ∂maxwellLaw := by
  rw [lintegral_map (markedMeas hu) (sectorMeas _)]
  change (∫⁻ z : Sector (n+1), ∑ i, u (z.1 i,z.2 i) ∂_) = _
  have hm (i : Fin (n+1)) : Measurable (fun z : Sector (n+1) => u (z.1 i,z.2 i)) := by fun_prop
  rw [lintegral_finset_sum _ (fun i _ => hm i)]
  simp_rw [markedIntegral Q _ hu]
  have hg : Measurable (fun y => ∫⁻ v, u (y,v) ∂Q) := Measurable.lintegral_prod_right hu
  have hk : Measurable (fun y => (sample maxwellLaw n) (openCenters d n y)*(∫⁻ v, u (y,v) ∂Q)) := (measurable_measure_prodMk_left (ν := sample maxwellLaw n) (openGraph d n)).mul hg
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sliceWeight,mul_assoc]
  rw [lintegral_const_mul _ (measurable_const.mul hk),lintegral_const_mul _ hk]
  have he := poissonSucc ha n
  push_cast at he ⊢
  rw [mul_left_comm _ (accept a d)⁻¹,← mul_assoc _ (poissonWeight a (n+1)),he]
  ac_rfl
end P23081
