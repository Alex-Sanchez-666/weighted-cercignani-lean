import IncomingFlux
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField} {s : ℕ}
  {y : ℝ → GasTuple s} {x : GasTuple s}

theorem CloudWindow.absFluxTime (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (ht : t ≤ treeWindow) (hm : Measurable y)
    (hy : ∀ r ∈ Icc 0 t, ParticlePath d r (packSector s (y r)) t (packSector s x)) :
    IntegrableOn (fun r => ∑ i : Fin s, branchIntegral d (incomingSeries f d (s+1) r) (y r) i)
      (Ioc 0 t) := by
  let C := envelopeFactor d (3/2) * treeRadius * treeRate * treeEnergy x * treeRadius^s
  have hi : IntegrableOn (fun _ => C) (Ioc (0:ℝ) t) := integrableOn_const (measure_Ioc_lt_top.ne)
  apply hi.mono' (Finset.measurable_fun_sum _ (fun i _ =>
    hf.absBranchMeas hd i measurable_id hm)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hu : r ∈ Icc 0 treeWindow := ⟨hr.1.le,hr.2.trans ht⟩
  have he : treeEnergy (y r) = treeEnergy x := (hy r ⟨hr.1.le,hr.2⟩).kinetic.symm
  have hR := zero_le_one.trans treeRadiusOne
  have hM : 0 ≤ envelopeFactor d (3/2) := by unfold envelopeFactor; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _ =>
    integral_nonneg fun w => integral_nonneg fun n => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  refine (branchSum hR (treeWindowSmall hu.2) hM d (incomingSeries f d (s+1) r) (y r)
    (fun i => Eventually.of_forall fun w => Eventually.of_forall fun n =>
      hf.incomingPoint hd hu _)).trans ?_
  unfold C
  rw [he]
  exact mul_le_mul_of_nonneg_left (capCeiling hu.2 x)
    (mul_nonneg (mul_nonneg (mul_nonneg hM hR) treeRateNonneg) (treeEnergyNonneg _))

theorem CloudWindow.signedFluxTime (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (ht : t ≤ treeWindow) (hm : Measurable y)
    (hy : ∀ r ∈ Icc 0 t, ParticlePath d r (packSector s (y r)) t (packSector s x)) :
    IntegrableOn (fun r => ∑ i : Fin s, signedBranch d (incomingSeries f d (s+1) r) (y r) i)
      (Ioc 0 t) := by
  have hg (i : Fin s) : Measurable (fun z : (ℝ × R3) × R3 =>
      inFlux f d z.1.1 (y z.1.1) i z.1.2 z.2) :=
    hf.fluxMeas hd i measurable_fst.fst (hm.comp measurable_fst.fst) measurable_fst.snd measurable_snd
  apply (hf.absFluxTime hd ht hm hy).mono' (Finset.measurable_fun_sum _ (fun i _ =>
    (((hg i).stronglyMeasurable.integral_prod_right' (ν := surface)).integral_prod_right'
      (ν := volume)).measurable)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs]
  exact signedBound (hf.fluxVelocityInt hd ⟨hr.1.le,hr.2.trans ht⟩ (y r))
end P23081
