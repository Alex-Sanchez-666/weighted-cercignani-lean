import ManyEstimate
open MeasureTheory InformationTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B t d θ L : ℝ} {f : GasField}
    {F G : Cloud → Cloud} {q : GasState → ℝ}

theorem CloudWindow.many (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hf : MeasurePreserving F (sectorVolume d) (sectorVolume d))
    (hg : Measurable G) (hinv : ∀ᵐ x ∂sectorVolume d, G (F x) = x)
    (hc : ∀ᵐ z ∂initialEnsemble h e d, (F z).1 = z.1)
    (h1 : FirstIntensity d ((initialEnsemble h e d).map F) q)
    (hb : ReadoutApproximation f t (d^θ) q) (hn : (∫ z, gasSection f t z) = 1)
    (hs : 1 ≤ |log d|) (hl : 1 ≤ L) (hk : d^θ ≤ 1/2)
    (hpos : ∀ z, 0 ≤ q z) (hu : ∀ᵐ z, q z ≤ L)
    (hEntropy : crossLog (gasSection f 0) (gasSection f 0) -
      crossLog (gasSection f t) (gasSection f t) = gasBudget f t) :
    let P := initialEnsemble h e d
    let π₀ := countLaw (d^2)⁻¹ d
    let n := meanN (d^2)⁻¹ d
    let C := fun M => samplingCost M π₀ n
    C (P.map F) ≠ ⊤ ∧ C P ≠ ⊤ ∧
    |(C (P.map F)).toReal - (C P).toReal - gasBudget f t| ≤
      manyRate L (T*budgetRate A*e^2)*bridgeScale d θ := by
  obtain ⟨hfin,_,he⟩ := hw.movingBest hp ht hd hq hf hg hinv hc h1 hb hn hs hl hk hpos hu
  obtain ⟨_,_,he₀⟩ := hw.initialBest hp hd
  have hv := (hw.marginalRate ht hn hd hq hs hl hk hb hpos hu).2.2
  have hv₀ := (hw.firstKL hp hd).2
  rw [← hw.firstMass hp hd] at hv₀
  have hj := (dynamicBridge hw hp ht hd hq hf hg hinv h1 hb hn hEntropy).2.2
  have hm : 0 < meanN (d^2)⁻¹ d := pos_of_mul_pos_right
    (show 0 < d^2*meanN (d^2)⁻¹ d by linarith [(scaledMean hd.1).1,initialSmall hd]) (sq_nonneg d)
  have hrate : 0 ≤ fewRate L 1*bridgeScale d θ := by
    have := fewRatePositive hl (by norm_num : (0:ℝ) ≤ 1)
    have := hd.1
    unfold bridgeScale
    positivity
  refine ⟨ENNReal.div_ne_top hfin (ENNReal.ofReal_pos.mpr hm).ne',(hw.initialBaseline hp hd).1,?_⟩
  exact manyEstimate hd hq hl (scaledMean hd.1) (hw.partialBudget ht) he he₀
    ⟨ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal hrate hv⟩
    ⟨ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal (by positivity) hv₀⟩ hj
end P23081
