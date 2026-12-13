import OverlapRate
open MeasureTheory Real Set Metric Filter
namespace P23081
noncomputable def hit (d r : ℝ) (y : R3) (n : ℕ) :=
  {x : Fin n → R3 | x ∈ allowed d n ∧ ∃ i, ‖y-x i‖ ≤ r}
noncomputable def hitProb (d r : ℝ) (y : R3) (n : ℕ) :=
  (sample maxwellLaw n).real (hit d r y n)
noncomputable def dropAt {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → R3) : Fin n → R3 :=
  fun j => x (i.succAbove j)
noncomputable def hitBox {n : ℕ} (r : ℝ) (y : R3) (S : Set (Fin n → R3)) (i : Fin (n+1)) :=
  {x : Fin (n+1) → R3 | ‖y-x i‖ ≤ r ∧ dropAt i x ∈ S}

theorem hitMeas (d r : ℝ) (y : R3) (n : ℕ) : MeasurableSet (hit d r y n) := by
  apply (allowedMeas d n).inter
  change MeasurableSet {x : Fin n → R3 | ∃ i, ‖y-x i‖ ≤ r}
  simp only [setOf_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_le (by fun_prop) measurable_const

variable {n : ℕ} {S : Set (Fin n → R3)} {d r : ℝ} {y : R3}
theorem hitBoxMeas (hS : MeasurableSet S) (i : Fin (n+1)) : MeasurableSet (hitBox r y S i) := by
  have hm : Measurable (dropAt i) := by unfold dropAt; fun_prop
  exact (measurableSet_le (by fun_prop : Measurable (fun x : Fin (n+1) → R3 => ‖y-x i‖))
    measurable_const).inter (hm hS)

theorem hitBoxMass (hS : MeasurableSet S) (i : Fin (n+1)) :
    (sample maxwellLaw (n+1)).real (hitBox r y S i) =
      maxwellLaw.real (closedBall y r)*(sample maxwellLaw n).real S := by
  have hh := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => maxwellLaw) i
  have he : hitBox r y S i = (MeasurableEquiv.piFinSuccAbove (fun _ => R3) i) ⁻¹'
      (closedBall y r ×ˢ S) := by
    ext x
    change (‖y-x i‖ ≤ r ∧ dropAt i x ∈ S) ↔ x i ∈ closedBall y r ∧ dropAt i x ∈ S
    rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
  rw [he,← measureReal_prod_prod]
  exact hh.measureReal_preimage (measurableSet_closedBall.prod hS).nullMeasurableSet

theorem hitUpper (d r : ℝ) (y : R3) (n : ℕ) :
    hitProb d r y (n+1) ≤ (n+1:ℝ)*maxwellLaw.real (closedBall y r)*available d n := by
  have hs : hit d r y (n+1) ⊆ ⋃ i, hitBox r y (allowed d n) i := by
    rintro x ⟨hx,i,hi⟩
    refine mem_iUnion.mpr ⟨i,hi,fun j k hjk => ?_⟩
    exact hx _ _ (Fin.succAbove_right_injective.ne hjk)
  refine (measureReal_mono (μ := sample maxwellLaw (n+1)) hs).trans
    ((measureReal_iUnion_fintype_le _).trans_eq ?_)
  simp [hitBoxMass (allowedMeas d n),available,mul_assoc]
end P23081
