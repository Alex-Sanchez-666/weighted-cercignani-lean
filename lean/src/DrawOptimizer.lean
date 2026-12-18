import DrawPooling
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

def sampleInf {s : ℕ} (U : Measure (GasTuple s)) :=
  ⨅ g : SamplerProfile, klDiv U (sample g.law s)

def LabelOptimizer {s : ℕ} (U : Measure (GasTuple s)) : Prop :=
  ∃ u : SamplerProfile, (∀ i : Fin s, u.law = U.map (eval i)) ∧
    sampleInf U = klDiv U (sample u.law s) ∧ sampleInf U ≠ ⊤ ∧
    ∀ g : SamplerProfile,
      (klDiv U (sample g.law s) = sampleInf U ↔ g.val =ᵐ[volume] u.val) ∧
      klDiv U (sample g.law s) = klDiv U (sample u.law s) + ENNReal.ofReal s * klDiv u.law g.law

lemma ordinary_optimum {P : Measure Cloud} [IsProbabilityMeasure (ordinaryLaw P s)]
    (hs : 1 ≤ s) {b : SamplerProfile} (hp : ∀ x, 0 < b.val x)
    (hf : klDiv (ordinaryLaw P s) (sample b.law s) ≠ ⊤) :
    LabelOptimizer (ordinaryLaw P s) := by
  let U := ordinaryLaw P s
  let i : Fin s := ⟨0,hs⟩
  let D := Measure.dirac s
  let C := U.map (packSector s)
  haveI : IsProbabilityMeasure C := Measure.isProbabilityMeasure_map (packSectorMeas s).aemeasurable
  obtain ⟨u,hu,hg⟩ := marginal_sampler i hf
  have hk : klDiv C (b.cloud D) ≠ ⊤ := (pack_KL b).trans_ne hf
  have hx := label_pool i hu
  have he : samplerInf C D = sampleInf U := iInf_congr fun g => pack_KL g
  obtain ⟨hbest,hfin,hiff⟩ := bestSampler hx hp hk hg
  refine ⟨u,fun j => hu.trans (same_label P i j),
    he.symm.trans (hbest.trans (pack_KL u)),he.symm.trans_ne hfin,fun g => ?_⟩
  change (klDiv U (sample g.law s) = sampleInf U ↔ _) ∧
    klDiv U (sample g.law s) = klDiv U (sample u.law s) + _
  rw [← pack_KL g,← pack_KL u,← he]
  exact ⟨hiff g,samplerDecomposition hx hp hk hg g⟩

end P23081.V3

