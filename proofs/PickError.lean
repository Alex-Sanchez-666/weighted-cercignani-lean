import PickLower
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField}

theorem CloudWindow.initialCorrelationError (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (s : ℕ) :
    ∃ p : GasTuple s → ℝ, OrderedDensity (initialEnsemble h e d) d p ∧ Measurable p ∧
      (∀ x, p x ≤ restrictedProduct f 0 d x) ∧
      (∫ x, |p x-restrictedProduct f 0 d x|) ≤ s*excludedCoeff*d + (s:ℝ)^2*d^2 ∧
      (∫ x, |p x-tupleDensity f 0 x|) ≤ s*excludedCoeff*d + (s:ℝ)^2*d^2 := by
  obtain ⟨p,ho,hm,hb⟩ := hw.initialOrderedDensity hp hd s
  have ht : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  haveI := hw.prepared hp
  let Q := preparation (perturb h e)
  have hi : Integrable (sampleWeight d s) (P23081.initialLaw d Q) := by
    simpa using (sampleWeightTransport hd Q measurable_id (Eventually.of_forall fun _ => rfl) s).1
  have hl := pickMassLower hd Q s
  have hl := hl.trans_eq (ho.mass hi)
  have hu (x : GasTuple s) : restrictedProduct f 0 d x ≤ tupleDensity f 0 x := by
    by_cases hx : x ∈ permitted d s
    · simp [restrictedProduct,hx]
    simpa [restrictedProduct,hx] using (hw.tuplePositive ht x).le
  have hi' := hw.tupleInt ht s
  have he : (∫ x, |p x-tupleDensity f 0 x|) ≤ s*excludedCoeff*d + (s:ℝ)^2*d^2 := by
    simp_rw [fun x => abs_sub_comm (p x) (tupleDensity f 0 x),
      fun x => abs_of_nonneg (sub_nonneg.mpr ((hb x).trans (hu x)))]
    rw [integral_sub hi' ho.int,tupleMass (hw.initialMass hp)]
    linarith
  refine ⟨p,ho,hm,hb,le_trans ?_ he,he⟩
  apply integral_mono (ho.int.sub' (hi'.indicator (permittedMeas d s))).abs (ho.int.sub' hi').abs
  intro x
  change |p x - restrictedProduct f 0 d x| ≤ |p x - tupleDensity f 0 x|
  simp only [abs_of_nonpos (sub_nonpos.mpr (hb x)),
    abs_of_nonpos (sub_nonpos.mpr ((hb x).trans (hu x)))]
  linarith [hu x]
end P23081
