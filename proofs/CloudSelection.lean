import DrawMeasure
open MeasureTheory Real Set Filter
namespace P23081
noncomputable section
def sampleWeight (d : ℝ) (s : ℕ) (z : Cloud) := tupleCount d s z.1
def ordinaryLaw (P : Measure Cloud) (s : ℕ) := drawNormalized P s (eligible s)
def orderedMeasure (P : Measure Cloud) (d : ℝ) (s : ℕ) := drawMeasure P s (sampleWeight d s)
variable {d : ℝ} {s : ℕ} {P : Measure Cloud}

theorem eligibleMeas (s : ℕ) : Measurable (eligible s) := cloudMeas fun n => by
  change Measurable (fun _ : Sector n => if s ≤ n then (1:ℝ) else 0)
  exact measurable_const

theorem eligibleNonneg (s : ℕ) (z : Cloud) : 0 ≤ eligible s z := by
  unfold eligible
  split <;> simp

theorem eligibleInt [IsFiniteMeasure P] (s : ℕ) : Integrable (eligible s) P :=
  (integrable_const (1:ℝ)).mono' (eligibleMeas s).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (eligibleNonneg s z)]
      unfold eligible
      split <;> simp)

theorem sampleWeightMeas (d : ℝ) (s : ℕ) : Measurable (sampleWeight d s) :=
  cloudMeas fun n => by change Measurable (fun _ : Sector n => tupleCount d s n); exact measurable_const

theorem sampleWeightNonneg (d : ℝ) (s : ℕ) (z : Cloud) : 0 ≤ sampleWeight d s z :=
  tupleCountNonneg _ _ _

theorem sampleEligible (d : ℝ) (s : ℕ) (z : Cloud) :
    sampleWeight d s z * eligible s z = sampleWeight d s z := by
  unfold eligible
  split
  · simp
  · next h => simp [sampleWeight,tupleCount,Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]

theorem ordinaryProb [IsFiniteMeasure P] (hi : Integrable (sampleWeight d s) P)
    (hp : 0 < ∫ z, sampleWeight d s z ∂P) : IsProbabilityMeasure (ordinaryLaw P s) := by
  apply drawProbability (eligibleMeas s) (eligibleNonneg s) (eligibleInt s)
  · intro z; unfold eligible; split <;> simp
  rw [integral_pos_iff_support_of_nonneg (eligibleNonneg s) (eligibleInt s)]
  rw [integral_pos_iff_support_of_nonneg (sampleWeightNonneg d s) hi] at hp
  apply hp.trans_le
  apply measure_mono
  intro z hz
  change sampleWeight d s z ≠ 0 at hz
  change eligible s z ≠ 0
  intro he
  have hh := sampleEligible d s z
  rw [he,mul_zero] at hh
  exact hz hh.symm

theorem sampleWeightTransport (hd : 0 < d) (Q : Measure R3) [IsProbabilityMeasure Q]
    {F : Cloud → Cloud} (hf : Measurable F) (hn : ∀ᵐ z ∂initialLaw d Q, (F z).1 = z.1) (s : ℕ) :
    Integrable (sampleWeight d s) ((initialLaw d Q).map F) ∧
    (∫ z, sampleWeight d s z ∂(initialLaw d Q).map F) =
      ∫ z, tupleCount d s z.1 ∂initialLaw d Q := by
  have hi : Integrable (sampleWeight d s) (initialLaw d Q) :=
    (countObservable Q (by positivity : 0 ≤ (d^2)⁻¹) (d := d) (tupleCountNonneg d s)
      (by simpa only [countTerm,mul_one] using
        (show Summable (fun n => countTerm d s (fun _ => 1) n) from (tupleMeanUpper hd s).1))).1
  have he : sampleWeight d s =ᵐ[initialLaw d Q] sampleWeight d s ∘ F :=
    hn.mono fun z hz => congrArg (tupleCount d s) hz.symm
  have hm := (sampleWeightMeas d s).aestronglyMeasurable (μ := (initialLaw d Q).map F)
  rw [integrable_map_measure hm hf.aemeasurable,integral_map hf.aemeasurable hm]
  exact ⟨hi.congr he,integral_congr_ae he.symm⟩
end
end P23081
