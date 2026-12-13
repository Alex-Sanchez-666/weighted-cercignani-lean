import SeriesDensity
import InitialDensity
import SnapshotFlow
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField}
noncomputable def startWeight (f : GasField) (d : ℝ) : Cloud → ENNReal :=
  (fun z => ENNReal.ofReal (exp (particleSum (fun y => log (gasSection f 0 y)) z))) *
  (noOverlap d).indicator (fun _ => (accept (d^2)⁻¹ d)⁻¹)

theorem CloudWindow.startMeas (hw : CloudWindow h T e A B f) (d : ℝ) :
    Measurable (startWeight f d) :=
  (particleSumMeas (hw.mild.sectionMeas 0).log).exp.ennreal_ofReal.mul
    (measurable_const.indicator (noOverlapMeas d))

theorem CloudWindow.startLaw (hw : CloudWindow h T e A B f) (hp : GasProfile h) (d : ℝ) :
    initialEnsemble h e d = (sectorVolume d).withDensity (startWeight f d) := by
  haveI := hw.prepared hp
  have hm : Measurable (gasSection f 0) := hw.mild.sectionMeas 0
  rw [initialEnsemble,hardConditioned,acceptProb,← hw.initialReference hp d,startWeight,
    withDensity_mul _ (particleSumMeas hm.log).exp.ennreal_ofReal
      (measurable_const.indicator (noOverlapMeas d)),
    withDensity_indicator (noOverlapMeas d),withDensity_const]
  rfl

theorem startSnapshot (hd : 0 < d) (f : GasField) {z u : Cloud}
    (he : forgetLabels z = forgetLabels u) : startWeight f d z = startWeight f d u := by
  have hn : z.1 = u.1 := by rw [← forgetSize z,← forgetSize u,he]
  rcases z with ⟨N,x⟩
  rcases u with ⟨M,y⟩
  change N = M at hn
  subst M
  by_cases hx : x.1 ∈ allowed d N
  · obtain ⟨p,rfl⟩ := matchSnapshot hd hx he
    have hz : (⟨N,x⟩ : Cloud) ∈ noOverlap d := hx
    have hy : (⟨N,permuteSector p x⟩ : Cloud) ∈ noOverlap d := permuteAllowed hx p
    have hs (a : GasState → ℝ) : particleSum a ⟨N,permuteSector p x⟩ = particleSum a ⟨N,x⟩ :=
      Equiv.sum_comp p (fun i => a (x.1 i,x.2 i))
    simp only [startWeight,Pi.mul_apply,indicator_of_mem hz,indicator_of_mem hy,hs]
  have hy : (⟨N,y⟩ : Cloud) ∉ noOverlap d := by
    intro h
    obtain ⟨p,rfl⟩ := matchSnapshot hd (show y.1 ∈ allowed d N from h) he.symm
    exact hx (permuteAllowed h p)
  have hz : (⟨N,x⟩ : Cloud) ∉ noOverlap d := hx
  simp only [startWeight,Pi.mul_apply,indicator_of_notMem hz,indicator_of_notMem hy,mul_zero]
end P23081
