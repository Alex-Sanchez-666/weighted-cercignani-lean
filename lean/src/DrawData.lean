import DrawRate
import RawDistance
import RawCeiling
import RawAverage
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

def drawEx (θ : ℝ) := min θ (1/3)
lemma drawEx_range (hq : θ ∈ Ioc 0 1) : drawEx θ ∈ Ioc 0 1 :=
  ⟨lt_min hq.1 (by norm_num),le_trans (min_le_left _ _) hq.2⟩
def drawMult := 4*drawConstant+1
def drawMoment := excludedCoeff*|tailConst*majorMass|
def drawSlope := 1+log (2*treeRadius)+gasLogConst
def drawKLRate := 2*(drawSlope*(drawMoment+tupleRate tupleBase drawMult)+16*drawConstant)

structure DrawData (f : GasField) (t δ θ : ℝ) {s : ℕ} (p u : GasTuple s → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ u x
  meas : Measurable u
  int : Integrable u
  cap : ∀ᵐ x, u x ≤ drawCap δ s*p x
  upper : ∀ᵐ x, p x ≤ treeRadius^s
  weight : Integrable (fun x => tupleWeight t x*u x)
  average : (∫ x, tupleWeight t x*u x) ≤
    (1+excludedCoeff*δ)*(∫ x : GasTuple s, tupleWeight t x*tupleDensity f t x)
  pp : Integrable p
  near : (∫ x, |u x-p x|) ≤ 4*drawError δ s
  approx : (∫ x, |p x-tupleDensity f t x|) ≤ δ^θ

variable {p u : GasTuple s → ℝ}

lemma draw_exists (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : δ ∈ Ioc 0 1) (hs : 1 ≤ s) (hT : T ≤ treeWindow)
    (ha : (∫ x : GasTuple s, |physicalSeries f δ t x-tupleDensity f t x|) ≤ δ^θ) :
    ∃ u : GasTuple s → ℝ, ordinaryLaw ((initialEnsemble h e δ).map (fun z => evolve δ z t)) s =
      pooledTuple u ∧ DrawData f t δ θ (physicalSeries f δ t) u := by
  haveI := hw.prepared hp
  let Q := preparation (perturb h e)
  let F := fun z => evolve δ z t
  have hf : Measurable F := evolveAt δ t
  have hn : ∀ᵐ z ∂initialLaw δ Q, (F z).1 = z.1 := Eventually.of_forall fun _ => rfl
  haveI hz : IsProbabilityMeasure ((initialLaw δ Q).map F) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  haveI : IsProbabilityMeasure ((initialEnsemble h e δ).map F) := hz
  obtain ⟨hm,ho⟩ := hw.physicalDensity hp hd.1 ht.1 s
  have hi := (sampleWeightTransport hd.1 Q hf hn s).1
  obtain ⟨u,hu,hj,hk,he⟩ := raw_density hd.1 hi ho
  obtain ⟨hw',hb⟩ := raw_average hw hp ht hd.1 hs hf hn
    ((hw.evolved hp hd.1).mono fun _ hz => hz t ht.1) hu hj he
  refine ⟨u,raw_normalize hu hk he,hu,hj,hk,raw_cap hd.1 hi ho hu hk he,
    hw.deepCeiling hp hd.1 hT ht s,hw',hb,ho.int,(raw_L1 hi ho hu hk he hj hm).trans ?_,ha⟩
  linarith [weight_error_flow hd Q hf hn s]

end P23081.V3

