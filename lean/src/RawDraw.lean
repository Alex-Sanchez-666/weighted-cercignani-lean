import DrawFluctuation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

def ordinaryRaw (P : Measure Cloud) (s : ℕ) := drawMeasure P s (eligible s)
def drawCap (δ : ℝ) (s : ℕ) := ((δ^2)^s)⁻¹

variable {P : Measure Cloud} [IsProbabilityMeasure P] {p : GasTuple s → ℝ}

lemma eligible_cap (hd : 0 < δ) (z : Cloud) :
    eligible s z ≤ drawCap δ s * sampleWeight δ s z := by
  unfold eligible drawCap sampleWeight tupleCount
  rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  split_ifs with hn
  · exact_mod_cast Nat.descFactorial_pos.mpr hn
  · positivity

omit [IsProbabilityMeasure P] in
lemma selected_integrable {w : Cloud → ℝ} (hi : Integrable w P) (hn : ∀ z, 0 ≤ w z)
    {E : Set (GasTuple s)} (hE : MeasurableSet E) :
    Integrable (fun z => w z*drawEvent E z) P := by
  have hk : Measurable (drawEvent E) := (drawEventMeas hE).ennreal_toReal
  apply hi.mono' (hi.aestronglyMeasurable.mul hk.aestronglyMeasurable)
  filter_upwards with z
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn z) (drawBounds E z).1)]
  exact mul_le_of_le_one_right (hn z) (drawBounds E z).2

lemma raw_le (hd : 0 < δ) (hi : Integrable (sampleWeight δ s) P)
    (hp : OrderedDensity P δ p) :
    ordinaryRaw P s ≤ ENNReal.ofReal (drawCap δ s) • densityLaw volume p := by
  rw [← hp.law]
  have hc : 0 ≤ drawCap δ s := by unfold drawCap; positivity
  apply Measure.le_iff.mpr
  intro E hE
  rw [ordinaryRaw,drawMeasureApply (eligibleMeas s) (eligibleNonneg s) (eligibleInt s) hE,
    Measure.smul_apply,smul_eq_mul,orderedMeasure,drawMeasureApply (sampleWeightMeas δ s)
      (sampleWeightNonneg δ s) hi hE,← ENNReal.ofReal_mul hc,← integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  apply integral_mono (selected_integrable (eligibleInt s) (eligibleNonneg s) hE)
    ((selected_integrable hi (sampleWeightNonneg δ s) hE).const_mul _)
  intro z
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (eligible_cap hd z) (drawBounds E z).1

lemma raw_finite (P : Measure Cloud) [IsProbabilityMeasure P] (s : ℕ) :
    IsFiniteMeasure (ordinaryRaw P s) := by
  constructor
  rw [ordinaryRaw,drawMeasureMass (eligibleMeas s) (eligibleNonneg s) (eligibleInt s)
    (fun z => by unfold eligible; split <;> simp)]
  exact ENNReal.ofReal_lt_top

lemma raw_density (hd : 0 < δ) (hi : Integrable (sampleWeight δ s) P)
    (hp : OrderedDensity P δ p) :
    ∃ u : GasTuple s → ℝ, (∀ x, 0 ≤ u x) ∧ Measurable u ∧ Integrable u ∧
      ordinaryRaw P s = densityLaw volume u := by
  let R := ordinaryRaw P s
  haveI : IsFiniteMeasure R := raw_finite P s
  have ha : R ≪ volume := by
    intro E hE
    apply le_zero_iff.mp
    refine (raw_le hd hi hp E).trans ?_
    rw [Measure.smul_apply,smul_eq_mul,show densityLaw volume p E = 0 from
      withDensity_absolutelyContinuous _ _ hE,mul_zero]
  refine ⟨fun x => (R.rnDeriv volume x).toReal, fun _ => ENNReal.toReal_nonneg,
    (Measure.measurable_rnDeriv _ _).ennreal_toReal, Measure.integrable_toReal_rnDeriv, ?_⟩
  refine (Measure.withDensity_rnDeriv_eq R volume ha).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [Measure.rnDeriv_lt_top R volume] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

end P23081.V3

