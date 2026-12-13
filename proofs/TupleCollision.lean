import SpatialBall
open MeasureTheory Real Set Filter Metric
namespace P23081
variable {s : ℕ} {d : ℝ}
noncomputable def permitted (d : ℝ) (s : ℕ) : Set (GasTuple s) :=
  (fun x : GasTuple s => fun i => (x i).1) ⁻¹' allowed d s

theorem permittedMeas (d : ℝ) (s : ℕ) : MeasurableSet (permitted d s) :=
  (show Measurable (fun x : GasTuple s => fun i => (x i).1) by fun_prop) (allowedMeas d s)

noncomputable def pairHit (d : ℝ) (i j : Fin s) : Set (GasTuple s) :=
  {x | i ≠ j ∧ ‖(x i).1 - (x j).1‖ ≤ d}

theorem pairHitBound (P : Measure GasState) [IsProbabilityMeasure P] {c : ℝ}
    (hb : ∀ y : R3, P.real (closedBall y d ×ˢ (univ : Set R3)) ≤ c) (i j : Fin s) :
    sample P s (pairHit d i j) ≤ ENNReal.ofReal c := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases hij : j = i
    · simp [pairHit,hij]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij
    let E : Set (GasState × GasTuple n) := {z | ‖z.1.1-(z.2 k).1‖ ≤ d}
    have hm : MeasurableSet E := measurableSet_le
      (show Measurable (fun z : GasState × GasTuple n => ‖z.1.1-(z.2 k).1‖) by fun_prop) measurable_const
    have hh := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) i
    refine le_trans (measure_mono (t := (MeasurableEquiv.piFinSuccAbove (fun _ => GasState) i) ⁻¹' E)
      (fun _ hx => hx.2)) ?_
    rw [sample,hh.measure_preimage hm.nullMeasurableSet,Measure.prod_apply_symm hm]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal c) ?_).trans_eq ?_
    · intro y
      have he : (fun x => (x,y)) ⁻¹' E = closedBall (y k).1 d ×ˢ (univ : Set R3) := by
        ext x
        simp [E,mem_closedBall,dist_eq_norm]
      dsimp only
      rw [he,← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (hb _)
    · simp

theorem tupleHitBound (P : Measure GasState) [IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ y : R3, P.real (closedBall y d ×ˢ (univ : Set R3)) ≤ c) (s : ℕ) :
    (sample P s).real (permitted d s)ᶜ ≤ (s:ℝ)^2*c := by
  have he : (permitted d s)ᶜ ⊆ ⋃ ij : Fin s × Fin s, pairHit d ij.1 ij.2 := by
    intro x hx
    change ¬ ∀ i j, i ≠ j → d < ‖(x i).1-(x j).1‖ at hx
    push_neg at hx
    obtain ⟨i,j,hi,hj⟩ := hx
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  have hu := ((measure_mono (μ := sample P s) he).trans (measure_iUnion_fintype_le _ _)).trans
    (Finset.sum_le_sum fun ij _ => pairHitBound P hb ij.1 ij.2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at hu
  have ht := ENNReal.toReal_mono (by finiteness) hu
  simpa [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,sq] using ht
end P23081
