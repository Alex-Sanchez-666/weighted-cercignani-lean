import PassageSum
open MeasureTheory Real Set
namespace P23081
variable {s k : ℕ} {ι κ : Type} {b : Bool} {d t : ℝ} {hd : 0 < d} {X : ℝ → GasTuple s}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable [Countable ι]

theorem sumWithEndpoint (g : Option ι → ENNReal) :
    ∑' i, g i = g none + ∑' i : ι, g (some i) := by
  let e := Equiv.optionEquivSumPUnit.{0,0} ι
  rw [← e.symm.tsum_eq g,ENNReal.summable.tsum_sum]
  simp [e,Equiv.optionEquivSumPUnit,add_comm]
  exact ENNReal.summable

theorem PatchFamily.total (U : PatchFamily ι k hd X t b) (hw : CloudWindow h T e A B f)
    (hx : Measurable X) :
    (∑' i, ∫⁻ p in U.zone i, U.density hw hx i p) =
      sliceMass (incomingWeight f d (if b then 0 else t)) (k+1) (X (if b then 0 else t)) +
      ∑' i, (U.patch i).flux f d X := by
  rw [sumWithEndpoint]
  congr 1
  · rw [PatchFamily.zone,Measure.restrict_univ]
    exact hw.endpointMass hd X _ _
  exact tsum_congr fun i => (hw.patchDensity hd hx (U.patch i)).choose_spec.2.2

omit [Countable ι] in
theorem PatchFamily.zoneMeas (U : PatchFamily ι k hd X t b) (i : Option ι) :
    MeasurableSet (U.zone i) := by
  cases i with
  | none => exact MeasurableSet.univ
  | some j => exact (U.patch j).regionMeas hd

theorem massCovered {N : ℕ} {E S : Set (GasTuple N)} (he : MeasurableSet E) (hs : MeasurableSet S)
    (hi : S ⊆ E) {g : GasTuple N → ENNReal}
    (ha : ∀ᵐ x, x ∈ E → g x ≠ 0 → x ∈ S) :
    (∫⁻ x in S, g x) = ∫⁻ x in E, g x := by
  rw [← lintegral_indicator hs,← lintegral_indicator he]
  apply lintegral_congr_ae
  filter_upwards [ha] with x hx
  by_cases h : x ∈ E
  · by_cases hg : g x = 0
    · simp [indicator,hg]
    rw [indicator_of_mem h,indicator_of_mem (hx h hg)]
  rw [indicator_of_notMem h,indicator_of_notMem (mt (@hi x) h)]
end P23081
