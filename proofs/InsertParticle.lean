import BlockedVolume
open MeasureTheory Real Set Metric
namespace P23081
variable {n : ℕ}

theorem insertAllowed (d : ℝ) (y : R3) (x : Fin n → R3) :
    Fin.cons y x ∈ allowed d (n+1) ↔ x ∈ allowed d n ∧ y ∈ avoid d x := by
  have he : y ∈ avoid d x ↔ ∀ i, d < ‖y-x i‖ := by
    simp [avoid,mem_closedBall,dist_eq_norm]
  rw [he]
  constructor
  · intro h
    constructor
    · intro i j hij
      simpa using h i.succ j.succ (by simpa)
    intro i
    simpa using h 0 i.succ (Ne.symm (Fin.succ_ne_zero i))
  · rintro ⟨hx,hy⟩ i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · intro _; simpa using hy _
    · rename_i i
      intro _
      simpa [norm_sub_rev (x i) y] using hy i
    · rename_i i j
      intro hij
      simpa using hx i j (by simpa using hij)

noncomputable def available (d : ℝ) (n : ℕ) :=
  (sample maxwellLaw n).real (allowed d n)

theorem probIndicator {X : Type*} [MeasurableSpace X] {s : Set X} (hs : MeasurableSet s)
    (P : Measure X) : P.real s = ∫ x, s.indicator (fun _ => (1:ℝ)) x ∂P := by
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]

theorem insertFormula (d : ℝ) (n : ℕ) :
    available d (n+1) = ∫ x in allowed d n, maxwellLaw.real (avoid d x) ∂sample maxwellLaw n := by
  let f := (allowed d (n+1)).indicator (fun _ => (1:ℝ))
  have hi : Integrable f (sample maxwellLaw (n+1)) :=
    (integrable_const _).indicator (allowedMeas _ _)
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => maxwellLaw) 0).symm
  have ht := (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
  rw [available,probIndicator (allowedMeas d _)]
  change (∫ x, f x ∂sample maxwellLaw (n+1)) = _
  unfold sample
  rw [← h.integral_comp' f]
  refine (integral_prod_symm _ ht).trans ?_
  rw [← integral_indicator (allowedMeas d n)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Fin.zero_succAbove,Function.comp_def]
  by_cases hx : x ∈ allowed d n
  · rw [indicator_of_mem hx,probIndicator (avoidMeas d x)]
    apply integral_congr_ae
    filter_upwards with y
    change f (Fin.cons y x) = _
    by_cases hy : y ∈ avoid d x
    · exact (indicator_of_mem ((insertAllowed d y x).mpr ⟨hx,hy⟩) _).trans (indicator_of_mem hy (fun _ => (1:ℝ))).symm
    · have hn := mt (fun h => ((insertAllowed d y x).mp h).2) hy
      exact (indicator_of_notMem hn _).trans (indicator_of_notMem hy _).symm
  simp [f,Set.indicator,insertAllowed,hx]
end P23081
