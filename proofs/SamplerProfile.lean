import PositiveLog
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
structure SamplerProfile where
  val : GasState → ℝ
  meas : Measurable val
  nonneg : ∀ x, 0 ≤ val x
  int : Integrable val
  mass : (∫ z, val z) = 1

namespace SamplerProfile
noncomputable def law (g : SamplerProfile) := profileLaw g.val
noncomputable def cloud (g : SamplerProfile) (A : Measure ℕ) := independentCloud A g.law
instance prob (g : SamplerProfile) : IsProbabilityMeasure g.law :=
  densityProbability g.nonneg g.int g.mass
instance cloudProb (g : SamplerProfile) (A : Measure ℕ) [IsProbabilityMeasure A] :
    IsProbabilityMeasure (g.cloud A) := independentProb A g.law

variable {b : SamplerProfile} (g : SamplerProfile)
theorem ratio (hp : ∀ x, 0 < b.val x) : g.law = densityLaw b.law (g.val/b.val) := by
  have hm : Measurable (g.val/b.val) := g.meas.div b.meas
  unfold law profileLaw densityLaw
  rw [← withDensity_mul _ b.meas.ennreal_ofReal hm.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.mul_apply,Pi.div_apply,← ENNReal.ofReal_mul (hp x).le,mul_div_cancel₀ _ (hp x).ne']

variable {A : Measure ℕ} [IsProbabilityMeasure A] {P : Measure Cloud} [IsProbabilityMeasure P]
    {u : SamplerProfile} {n : ℝ}
theorem finite (h : Pooling P u.law n) (hp : ∀ x, 0 < b.val x)
    (hf : klDiv P (b.cloud A) ≠ ⊤) (hg : klDiv u.law b.law ≠ ⊤) :
    klDiv P (g.cloud A) ≠ ⊤ ↔ klDiv u.law g.law ≠ ⊤ := by
  have hm : Measurable (g.val/b.val) := g.meas.div b.meas
  have hn (x) : 0 ≤ (g.val/b.val) x := div_nonneg (g.nonneg x) (hp x).le
  exact h.finiteKL hf hg hm hn (independentRatio A g.meas g.nonneg g.int b.meas hp b.int)
    (ratio (b := b) g hp) (positiveLog hg hm hn (ratio (b := b) g hp))

theorem difference (h : Pooling P u.law n) (hp : ∀ x, 0 < b.val x)
    (hf : klDiv P (b.cloud A) ≠ ⊤) (hg : klDiv u.law b.law ≠ ⊤) (ht : klDiv u.law g.law ≠ ⊤) :
    klDiv P (g.cloud A) ≠ ⊤ ∧ (klDiv P (b.cloud A)).toReal - (klDiv P (g.cloud A)).toReal =
      n*((klDiv u.law b.law).toReal - (klDiv u.law g.law).toReal) :=
  h.differenceKL hf hg (w := g.val/b.val) (g.meas.div b.meas)
    (fun x => div_nonneg (g.nonneg x) (hp x).le)
    (independentRatio A g.meas g.nonneg g.int b.meas hp b.int) (ratio (b := b) g hp) ht
end SamplerProfile
end P23081
