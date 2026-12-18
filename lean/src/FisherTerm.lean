import UniformGrazing
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure PositiveC1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) : Prop where
  smooth : ContDiff ℝ 1 F
  pos : ∀ x, 0 < F x

section Regular
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : E → ℝ} {a : ℝ}

lemma PositiveC1.add (h : PositiveC1 F) (g : PositiveC1 G) : PositiveC1 (F+G) :=
  ⟨h.smooth.add g.smooth,fun x => add_pos (h.pos x) (g.pos x)⟩
lemma PositiveC1.scale (h : PositiveC1 F) (ha : 0 < a) : PositiveC1 (a • F) :=
  ⟨contDiff_const.mul h.smooth,fun x => mul_pos ha (h.pos x)⟩
lemma PositiveC1.sqrt (h : PositiveC1 F) : PositiveC1 (fun x => √(F x)) :=
  ⟨h.smooth.sqrt (fun x => (h.pos x).ne'),fun x => sqrt_pos.mpr (h.pos x)⟩

end Regular

lemma PositiveC1.tensor {g h : Density d} (hg : PositiveC1 g) (hh : PositiveC1 h) :
    PositiveC1 (tensor2 g h) :=
  ⟨(hg.smooth.comp contDiff_fst).mul (hh.smooth.comp contDiff_snd),
    fun _ => mul_pos (hg.pos _) (hh.pos _)⟩

def fisherTerm (γ : ℝ) (F : Phase d → ℝ) (i j : Fin d) (p : Phase d) :=
  kinetic γ (radius p) * ENNReal.ofReal ((classicalField F i j p)^2 / F p)
def fisherCost (γ : ℝ) (F : Phase d → ℝ) (i j : Fin d) :=
  ∫⁻ p, fisherTerm γ F i j p

lemma fisher_meas (γ : ℝ) {F : Phase d → ℝ} (h : PositiveC1 F) (i j : Fin d) :
    Measurable (fisherTerm γ F i j) := by
  have hm := ((classical_cont h.smooth i j).pow 2).measurable.div h.smooth.continuous.measurable
  refine Measurable.mul ?_ hm.ennreal_ofReal
  unfold kinetic; fun_prop

lemma fisher_combine {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℝ) :
    (a+b)^2/(x+y) ≤ a^2/x + b^2/y := by
  field_simp
  nlinarith [sq_nonneg (a*y-b*x)]

end P23081.V3

