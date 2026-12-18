import TranslatedGaussian
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ t : ℝ} {u v : Vel d} {p : Phase d}

lemma component_le_norm (x : Vel d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm (unitCoord i) x
  simpa [unitCoord,EuclideanSpace.inner_single_left] using h

lemma coord_norm (i : Fin d) : ‖unitCoord i‖ = 1 := by simp [unitCoord]

lemma generator_bound (p : Phase d) (i j : Fin d) :
    ‖(generator i j p).1‖ ≤ 2*radius p ∧ ‖(generator i j p).2‖ ≤ 2*radius p := by
  have h (a b : Vel d) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      ‖(p.1-p.2) i • a - (p.1-p.2) j • b‖ ≤ 2*radius p := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,ha,hb,mul_one,mul_one,two_mul]
    exact add_le_add (component_le_norm _ i) (component_le_norm _ j)
  exact ⟨h _ _ (coord_norm j) (coord_norm i),
    h _ _ ((norm_neg _).trans (coord_norm j)) ((norm_neg _).trans (coord_norm i))⟩

lemma generator_opp (p : Phase d) (i j : Fin d) :
    (generator i j p).2 = -(generator i j p).1 := by
  simp [generator,relCoord,sub_eq_add_neg,add_comm]

lemma field_self (ht : 1 ≤ t) (u : Vel d) (p : Phase d) (i j : Fin d) :
    classicalField (gaussianPair t u u) i j p = 0 := by
  rw [classicalField,gaussian_slope ht]
  have h := generator_orth i j p
  have hz := generator_opp p i j
  have he : ⟪p.1-u,(generator i j p).1⟫ + ⟪p.2-u,(generator i j p).2⟫ = 0 := by
    rw [inner_sub_left,inner_sub_left]
    have hu := congrArg (fun z => ⟪u,z⟫) hz
    dsimp only at hu
    rw [inner_neg_right] at hu
    linarith
  rw [he,mul_zero,zero_mul]

lemma fisher_self (ht : 1 ≤ t) (γ : ℝ) (u : Vel d) :
    FisherBound γ (translated t u) (translated t u) 0 := by
  intro i j
  change fisherCost γ (gaussianPair t u u) i j ≤ 0
  simp [fisherCost,fisherTerm,field_self ht]

end P23081.V3

