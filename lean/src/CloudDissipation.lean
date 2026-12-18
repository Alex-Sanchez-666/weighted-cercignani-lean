import WholeComparison
import UniformSampling
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}

def cloudKernel := product hardSection.γ (foldDensity hardSection.b)

lemma cloud_int (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (sphereKernel hardSection (entropyPair hardSection (f t x))) sphereBase := by
  have hm : Measurable (f t x) := (hw.mild.sectionMeas t).comp
    (f := fun v => (x,v)) (measurable_const.prodMk measurable_id)
  apply (kernelIntegrable hardSection (entropyPairMeas hardSection hm)
    (entropyExchange hardSection _) (entropyDiagonal hardSection _)).mpr
  apply (hw.hardIntegral ht x).1.congr
  filter_upwards with z
  simp only [hardTerm,gasDiss,reducedKernel,entropyPair,(postShift z).1,(postShift z).2,
    hardFold,show hardSection.γ = 1 from rfl,Real.rpow_one]
  ring

lemma cloud_point (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (x : R3) :
    ENNReal.ofReal (D hardSection (f t x)) = diss cloudKernel (f t x) := by
  have hm : Measurable (f t x) := (hw.mild.sectionMeas t).comp
    (f := fun v => (x,v)) (measurable_const.prodMk measurable_id)
  rw [← sphereDEq hardSection hm]
  exact sphere_agrees hardSection hm (hw.mild.strictPos hw.time hw.small ht x) (cloud_int hw ht x)

theorem cloud_rate (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    ENNReal.ofReal (gasProduction f t) = ∫⁻ x, diss cloudKernel (f t x) := by
  unfold gasProduction
  rw [ofReal_integral_eq_lintegral_ofReal (hw.productionBound ht).1
    (ae_of_all _ fun x => (hw.hardIntegral ht x).2.1)]
  exact lintegral_congr (cloud_point hw ht)

theorem cloud_budget (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    ENNReal.ofReal (gasBudget f t) = ∫⁻ s in Ioc 0 t, ∫⁻ x, diss cloudKernel (f s x) := by
  have ha : ∀ᵐ s ∂volume.restrict (Ioc 0 t), s ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ⟨hs.1.le,hs.2.trans ht.2⟩
  have hi := hw.budgetBound.1.mono_set (Ioc_subset_Ioc le_rfl ht.2)
  unfold gasBudget
  rw [ofReal_integral_eq_lintegral_ofReal hi (ha.mono fun _ hs => (hw.productionBound hs).2.1)]
  exact lintegral_congr_ae (ha.mono fun _ hs => cloud_rate hw hs)

end P23081.V3

