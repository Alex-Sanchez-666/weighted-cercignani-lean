import RawDraw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

variable {P : Measure Cloud} [IsProbabilityMeasure P] {p u : GasTuple s → ℝ}

lemma raw_distance (hi : Integrable (sampleWeight δ s) P)
    (hp : OrderedDensity P δ p) (hu : ∀ x, 0 ≤ u x) (hj : Integrable u)
    (he : ordinaryRaw P s = densityLaw volume u)
    {E : Set (GasTuple s)} (hE : MeasurableSet E) :
    |∫ x in E, u x-p x| ≤ ∫ z, |sampleWeight δ s z-1| ∂P := by
  rw [integral_sub hj.integrableOn hp.int.integrableOn,← densityEvent hu hj hE,
    ← densityEvent hp.nonneg hp.int hE,← he,← hp.law,ordinaryRaw,orderedMeasure,
    Measure.real,Measure.real,
    drawMeasureApply (eligibleMeas s) (eligibleNonneg s) (eligibleInt s) hE,
    drawMeasureApply (sampleWeightMeas δ s) (sampleWeightNonneg δ s) hi hE,
    ENNReal.toReal_ofReal (integral_nonneg fun z => mul_nonneg (eligibleNonneg s z) (drawBounds E z).1),
    ENNReal.toReal_ofReal (integral_nonneg fun z => mul_nonneg (sampleWeightNonneg δ s z) (drawBounds E z).1)]
  have h1 := selected_integrable (eligibleInt (P := P) s) (eligibleNonneg s) hE
  have h2 := selected_integrable hi (sampleWeightNonneg δ s) hE
  rw [← integral_sub h1 h2]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (h1.sub h2).abs (hi.sub (integrable_const _)).abs
  intro z
  change |eligible s z * drawEvent E z - sampleWeight δ s z * drawEvent E z| ≤ |sampleWeight δ s z-1|
  rw [← sub_mul,abs_mul,abs_of_nonneg (drawBounds E z).1]
  apply (mul_le_of_le_one_right (abs_nonneg _) (drawBounds E z).2).trans
  by_cases h : s ≤ z.1
  · simp [eligible,h,abs_sub_comm]
  simp [eligible,h,sampleWeight,tupleCount,Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp h)]

lemma raw_L1 (hi : Integrable (sampleWeight δ s) P)
    (hp : OrderedDensity P δ p) (hu : ∀ x, 0 ≤ u x) (hj : Integrable u)
    (he : ordinaryRaw P s = densityLaw volume u) (hm : Measurable u) (hk : Measurable p) :
    (∫ x, |u x-p x|) ≤ 2*∫ z, |sampleWeight δ s z-1| ∂P := by
  let E := {x | p x ≤ u x}
  have hE : MeasurableSet E := measurableSet_le hk hm
  rw [← integral_add_compl (μ := volume) hE (show Integrable (fun x => |u x-p x|) from (hj.sub hp.int).abs),two_mul]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (raw_distance hi hp hu hj he hE))
    apply setIntegral_congr_fun hE
    intro x hx
    exact abs_of_nonneg (sub_nonneg.mpr hx)
  · refine le_trans (le_of_eq ?_) ((neg_le_abs _).trans (raw_distance hi hp hu hj he hE.compl))
    rw [← integral_neg]
    apply setIntegral_congr_fun hE.compl
    intro x hx
    exact abs_of_neg (sub_neg.mpr (not_le.mp hx))

end P23081.V3

