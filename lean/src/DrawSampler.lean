import DrawMap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

lemma law_sampler (G : Measure GasState) [IsProbabilityMeasure G] (hg : G ≪ volume) :
    ∃ g : SamplerProfile, g.law = G := by
  let g : SamplerProfile := {
    val := fun x => (G.rnDeriv volume x).toReal
    meas := (Measure.measurable_rnDeriv _ _).ennreal_toReal
    nonneg := fun _ => ENNReal.toReal_nonneg
    int := Measure.integrable_toReal_rnDeriv
    mass := by rw [Measure.integral_toReal_rnDeriv hg]; simp }
  refine ⟨g,?_⟩
  refine Eq.trans ?_ (Measure.withDensity_rnDeriv_eq G volume hg)
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top G volume] with x hx
  exact ENNReal.ofReal_toReal hx.ne

lemma marginal_sampler {U : Measure (GasTuple s)} [IsProbabilityMeasure U]
    (i : Fin s) {b : SamplerProfile} (hf : klDiv U (sample b.law s) ≠ ⊤) :
    ∃ g : SamplerProfile, g.law = U.map (eval i) ∧ klDiv g.law b.law ≠ ⊤ := by
  haveI := Measure.isProbabilityMeasure_map (μ := U) (measurable_pi_apply i).aemeasurable
  have hk := finite_marginal (measurable_pi_apply i) hf
  have he : (sample b.law s).map (eval i) = b.law :=
    (measurePreserving_eval (fun _ : Fin s => b.law) i).map_eq
  rw [he] at hk
  have hg : b.law ≪ volume := withDensity_absolutelyContinuous _ _
  obtain ⟨g,hh⟩ := law_sampler _ ((klDiv_ne_top_iff.mp hk).1.trans hg)
  exact ⟨g,hh,by rwa [hh]⟩

end P23081.V3

