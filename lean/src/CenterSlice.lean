import ThinnedEntropy
open MeasureTheory Real Set Filter
namespace P23081

noncomputable def openCenters (d : ℝ) (n : ℕ) (y : R3) := allowed d n \ hit d d y n
theorem openCentersMeas (d : ℝ) (n : ℕ) (y : R3) : MeasurableSet (openCenters d n y) :=
  (allowedMeas _ _).diff (hitMeas _ _ _ _)

theorem openGraph (d : ℝ) (n : ℕ) :
    MeasurableSet {z : R3 × (Fin n → R3) | z.2 ∈ openCenters d n z.1} :=
  (measurable_snd (allowedMeas d n)).diff (rejectedMeas d n)

theorem splitAllowed {n : ℕ} (d : ℝ) (i : Fin (n+1)) (x : Fin (n+1) → R3) :
    x ∈ allowed d (n+1) ↔ dropAt i x ∈ openCenters d n (x i) := by
  constructor
  · intro hx
    have hh : dropAt i x ∈ allowed d n := fun j k hjk =>
      hx _ _ (Fin.succAbove_right_injective.ne hjk)
    refine ⟨hh,?_⟩
    rintro ⟨_,j,hj⟩
    exact (hx i (i.succAbove j) (i.succAbove_ne j).symm).not_ge hj
  intro hx
  have hf (j : Fin (n+1)) (hj : j ≠ i) : d < ‖x i-x j‖ := by
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    exact lt_of_not_ge fun h => hx.2 ⟨hx.1,k,h⟩
  intro j k hjk
  by_cases hj : j = i
  · subst j; exact hf k hjk.symm
  by_cases hk : k = i
  · subst k; rw [norm_sub_rev]; exact hf j hj
  obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hj
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hk
  exact hx.1 u v (fun he => hjk (congrArg i.succAbove he))

theorem centerSlice {n : ℕ} (d : ℝ) (i : Fin (n+1)) {u : R3 → ENNReal} (hu : Measurable u) :
    (∫⁻ x in allowed d (n+1), u (x i) ∂sample maxwellLaw (n+1)) =
    ∫⁻ y, (sample maxwellLaw n) (openCenters d n y)*u y ∂maxwellLaw := by
  let F := {z : R3 × (Fin n → R3) | z.2 ∈ openCenters d n z.1}.indicator (fun z => u z.1)
  have hm : Measurable F := (hu.comp measurable_fst).indicator (openGraph d n)
  have hh := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => maxwellLaw) i
  rw [← lintegral_indicator (allowedMeas _ _)]
  calc
    _ = ∫⁻ z, F z ∂maxwellLaw.prod (sample maxwellLaw n) := by
      refine Eq.trans ?_ (hh.lintegral_comp hm)
      apply lintegral_congr
      intro x
      change _ = F (x i,dropAt i x)
      simp [F,Set.indicator]
      by_cases hx : x ∈ allowed d (n+1)
      · simp [hx,(splitAllowed d i x).mp hx]
      simp [hx,mt (splitAllowed d i x).mpr hx]
    _ = _ := by
      rw [lintegral_prod F hm.aemeasurable]
      apply lintegral_congr
      intro y
      have he : (fun x => F (y,x)) = (openCenters d n y).indicator (fun _ => u y) := by
        funext x
        simp [F,Set.indicator]
      rw [he,lintegral_indicator (openCentersMeas _ _ _),lintegral_const,
        Measure.restrict_apply_univ,mul_comm]
end P23081
