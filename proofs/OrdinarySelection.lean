import SelectionBound
open MeasureTheory Real Set Filter
namespace P23081
theorem ordinarySelection {d θ D : ℝ} (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hk : d ≤ 1/4) {s : ℕ} (hs : (s:ℝ) ≤ |log d|) (Q : Measure R3) [IsProbabilityMeasure Q]
    (hm : 1-D*d^θ ≤ ∫ z : Cloud, tupleCount d s z.1 ∂initialLaw d Q)
    {F : Cloud → Cloud} (hf : Measurable F) (hn : ∀ᵐ z ∂initialLaw d Q, (F z).1 = z.1)
    {K : Cloud → ℝ} (hK : Measurable K) (hb : ∀ z, K z ∈ Icc (0:ℝ) 1) :
    let P := (initialLaw d Q).map F
    |selected P (eligible s) K - selected P (fun z => tupleCount d s z.1) K| ≤
      4*√(8+2*D)*d^(θ/2) := by
  have hp := hd.1
  have hmeas : Measurable (fun z : Cloud => tupleCount d s z.1) :=
    cloudMeas fun n => by change Measurable (fun _ : Sector n => tupleCount d s n); exact measurable_const
  have hsq : Measurable (fun z : Cloud => (tupleCount d s z.1-1)^2) := by fun_prop
  have hi : Integrable (fun z : Cloud => tupleCount d s z.1) (initialLaw d Q) :=
    (countObservable Q (by positivity : 0 ≤ (d^2)⁻¹) (d := d) (tupleCountNonneg d s)
      (by simpa only [countTerm,mul_one] using
        (show Summable (fun n => countTerm d s (fun _ => 1) n) from (tupleMeanUpper hp s).1))).1
  have he (g : ℕ → ℝ) : (fun z : Cloud => g z.1) =ᵐ[initialLaw d Q] (fun z : Cloud => g z.1) ∘ F :=
    hn.mono fun z hz => congrArg g hz.symm
  obtain ⟨hj,ht⟩ := tupleFluctuation hd hq hk hs Q hm
  have hv : (∫ z : Cloud, (tupleCount d s z.1-1)^2 ∂(initialLaw d Q).map F) ≤ (8+2*D)*d^θ := by
    rw [integral_map hf.aemeasurable hsq.aestronglyMeasurable]
    exact (integral_congr_ae (he (fun n => (tupleCount d s n-1)^2)).symm).trans_le ht
  haveI : IsProbabilityMeasure ((initialLaw d Q).map F) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hu := selectionBound
    ((integrable_map_measure hmeas.aestronglyMeasurable hf.aemeasurable).mpr
      (hi.congr (he (tupleCount d s))))
    ((integrable_map_measure hsq.aestronglyMeasurable hf.aemeasurable).mpr
      (hj.congr (he (fun n => (tupleCount d s n-1)^2)))) hv hK hb
  rw [Real.sqrt_mul' _ (by positivity),Real.sqrt_eq_rpow (d^θ),← Real.rpow_mul hp.le,
    show θ*(1/2) = θ/2 by ring,← mul_assoc] at hu
  exact hu
end P23081
