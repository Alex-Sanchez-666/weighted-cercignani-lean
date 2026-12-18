import LandauCoords
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def arcVelocity (r : ℝ) (y : Dir d) : Phase d :=
  ((2:ℝ)⁻¹*r) • (y.val,-y.val)

variable {r : ℝ} {x y : Dir d} {p : Phase d}

lemma generator_eval (A : Phase d →L[ℝ] ℝ) (he : p.1-p.2 = r • x.val)
    (i j : Fin d) : A (generator i j p) =
    (r*x.val i)*A (relCoord j) - (r*x.val j)*A (relCoord i) := by
  rw [generator,he]; simp

lemma project_generator (A : Phase d →L[ℝ] ℝ) (he : p.1-p.2 = r • x.val)
    (h : ⟪x.val,y.val⟫ = 0) (i : Fin d) :
    ∑ j, y.val j * A (generator i j p) = x.val i * (r*A (y.val,-y.val)) := by
  have hh : ∑ j, y.val j * x.val j = 0 := by rw [coord_inner,real_inner_comm,h]
  have e (j : Fin d) : y.val j * A (generator i j p) =
      (r*x.val i)*(y.val j * A (relCoord j)) -
      (r*A (relCoord i)) * (y.val j * x.val j) := by
    rw [generator_eval A he]; ring
  simp only [e, Finset.sum_sub_distrib,← Finset.mul_sum,hh,eval_relCoord]
  ring

lemma resolve_tangent (A : Phase d →L[ℝ] ℝ) (he : p.1-p.2 = r • x.val)
    (h : ⟪x.val,y.val⟫ = 0) :
    ∑ i, x.val i * ∑ j, y.val j * A (generator i j p) = 2 * A (arcVelocity r y) := by
  simp_rw [project_generator A he h,← mul_assoc (x.val _) (x.val _),← sq]
  rw [← Finset.sum_mul,coord_sq,arcVelocity,map_smul,smul_eq_mul]
  ring

lemma bound_tangent (F : Phase d → ℝ) (he : p.1-p.2 = r • x.val)
    (h : ⟪x.val,y.val⟫ = 0) :
    ENNReal.ofReal ((fderiv ℝ F p (arcVelocity r y))^2) ≤ fieldCost (classicalField F) p := by
  have hi := perpendicular_CS x y (fun i j => fderiv ℝ F p (generator i j p))
  rw [resolve_tangent _ he h] at hi
  refine le_trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hi)) ?_
  · nlinarith [sq_nonneg (fderiv ℝ F p (arcVelocity r y))]
  simp only [fieldCost,classicalField,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),le_refl]

end P23081.V3

