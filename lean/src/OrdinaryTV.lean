import PooledParticle
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def eventTV {X : Type*} [MeasurableSpace X] (P Q : Measure X) :=
  ⨆ E : {E : Set X // MeasurableSet E}, |P.real E.1 - Q.real E.1|

noncomputable def ordinaryRate (D : ℝ) := 4*√(8+2*D)+4*D

theorem ordinaryTV {d θ D : ℝ} (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hk : d ≤ 1/4) {s : ℕ} (hl : 1 ≤ s) (hs : (s:ℝ) ≤ |log d|) (Q : Measure R3) [IsProbabilityMeasure Q]
    {F : Cloud → Cloud} (hf : Measurable F) (hn : ∀ᵐ z ∂initialLaw d Q, (F z).1 = z.1)
    {u q : GasState → ℝ} {p : GasTuple s → ℝ}
    (hu : ∀ z, 0 ≤ u z) (hi : Integrable u) (hm : (∫ z, u z) = 1)
    (hp : OrderedDensity ((initialLaw d Q).map F) d p)
    (he : (∫ x, |p x-iidDensity u x|) ≤ D*d^θ)
    (hg : ∀ z, 0 ≤ q z) (hj : Integrable q) (ha : (∫ z, |q z-u z|) ≤ D*d^θ)
    (hsmall : D*d^θ ≤ 1/2) :
    let P := (initialLaw d Q).map F
    IsProbabilityMeasure (ordinaryLaw P s) ∧
    IsProbabilityMeasure (sample (profileLaw (normalizedOne q)) s) ∧
    eventTV (ordinaryLaw P s) (sample (profileLaw (normalizedOne q)) s) ≤
      ordinaryRate D*(d^(θ/2)+s*d^θ) := by
  obtain ⟨h₁,h₂,h₃⟩ := ordinaryBound hd hq hk hs Q hf hn hu hi hm hp he hg hj ha hsmall
  refine ⟨h₁,h₂,?_⟩
  haveI : Nonempty {E : Set (GasTuple s) // MeasurableSet E} := ⟨⟨univ,MeasurableSet.univ⟩⟩
  apply ciSup_le
  intro E
  apply (h₃ E.1 E.2).trans
  have hpos := hd.1
  have hη : 0 ≤ D*d^θ := (integral_nonneg fun _ => abs_nonneg _).trans ha
  have hD := nonneg_of_mul_nonneg_left hη (by positivity : 0 < d^θ)
  have hss : (1:ℝ) ≤ s := by exact_mod_cast hl
  unfold ordinaryRate
  linarith [mul_nonneg (sub_nonneg.mpr hss) hη,
    show 0 ≤ D*d^(θ/2) by positivity,show 0 ≤ √(8+2*D)*s*d^θ by positivity]
end P23081
