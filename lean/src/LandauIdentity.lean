import LandauCriterion
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f : Density d}

def logD (f : Density d) (x : Vel d) :=
  fderiv ℝ (fun z => log (f z)) x

def logPair (f : Density d) (p : Phase d) :=
  (log (f p.1)+log (f p.2))/2

lemma PositiveC1.root_exp (h : PositiveC1 f) (p : Phase d) :
    rootPair f p = exp (logPair f p) := by
  rw [rootPair,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (h.pos _),
    Real.rpow_def_of_pos (h.pos _),← Real.exp_add,logPair]
  congr 1
  ring

lemma PositiveC1.root_smooth (h : PositiveC1 f) : ContDiff ℝ 1 (rootPair f) := by
  have he : rootPair f = fun p => √(tensor2 f f p) := by
    ext p; simp only [rootPair,tensor2,Real.sqrt_mul (h.pos _).le]
  rw [he]
  exact (h.tensor h).sqrt.smooth

lemma PositiveC1.relative_log (h : PositiveC1 f) (p : Phase d) (i : Fin d) :
    fderiv ℝ (rootPair f) p (relCoord i) = rootPair f p / 2 *
      (logD f p.1 (unitCoord i)-logD f p.2 (unitCoord i)) := by
  have hd : Differentiable ℝ (fun x => log (f x)) :=
    (h.smooth.differentiable le_rfl).log (fun x => (h.pos x).ne')
  have ha := line_value hd p.1 (unitCoord i)
  have hb := line_value hd p.2 (-unitCoord i)
  have hc := (((ha.add hb).div_const 2).exp)
  have hu := line_value (h.root_smooth.differentiable le_rfl) p (relCoord i)
  simp_rw [h.root_exp] at hu
  refine (hu.unique hc).trans ?_
  simp only [Pi.add_apply,zero_smul,add_zero,map_neg,h.root_exp,logPair,logD]
  ring

def logWedge (f : Density d) (i j : Fin d) (p : Phase d) :=
  let z := fun k => logD f p.1 (unitCoord k)-logD f p.2 (unitCoord k)
  (p.1-p.2) i * z j - (p.1-p.2) j * z i

theorem PositiveC1.landau_formula (h : PositiveC1 f) :
    LandRep (rootPair f) (fun i j p => rootPair f p / 2 * logWedge f i j p) := by
  have he : (fun i j p => rootPair f p / 2 * logWedge f i j p) =
      classicalField (rootPair f) := by
    funext i j p
    simp only [classicalField,generator,map_sub,map_smul,smul_eq_mul,h.relative_log,logWedge]
    ring
  rw [he]
  exact classical_rep h.root_smooth

end P23081.V3

