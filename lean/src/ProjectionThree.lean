import SignedSpectral
import OrthogonalMode
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def gaussLift (g : Vel d → ℝ) (x : Vel d) := √(maxwell x) * g x

def GaussianL2 (g : Vel d → ℝ) :=
  Measurable g ∧ Integrable (fun x => maxwell x * g x^2)

variable {g : R3 → ℝ} {a : Coeff}

lemma GaussianL2.lift {u : Vel d → ℝ} (h : GaussianL2 u) : SqInt (gaussLift u) := by
  refine ⟨maxwell_cont.measurable.sqrt.mul h.1,?_⟩
  simpa only [gaussLift,mul_pow,fun x : Vel d => Real.sq_sqrt (maxwell_pos x).le] using
    (show Integrable (fun x => maxwell x * u x ^ 2) from h.2)

lemma gaussian_mode (a : Coeff) : GaussianL2 (mode a) := by
  refine ⟨(modeCont _).measurable,?_⟩
  simpa only [standard3,sq,mul_assoc] using gramFinite a a

lemma GaussianL2.tests (h : GaussianL2 g) : MomentFinite g := by
  intro a
  have he := h.lift.prod_int (gaussian_mode a).lift
  convert he using 1
  funext x
  rw [gaussLift,gaussLift,mul_mul_mul_comm _ (g x),Real.mul_self_sqrt (maxwell_pos x).le,
      standard3,mul_assoc]

theorem GaussianL2.project (h : GaussianL2 g) : ∃! a, Projects g a := by
  have hm := h.tests
  have he (a : Coeff) : Projects g a ↔ modeGram a = testingDual hm := by
    unfold Projects
    rw [LinearMap.ext_iff]
    apply forall_congr'
    intro b
    change (∫ x, M x*(g x-mode a x)*mode b x) = 0 ↔
      (∫ x, M x*mode a x*mode b x) = ∫ x, M x*g x*mode b x
    simp only [mul_sub,sub_mul,integral_sub (hm b) (gramFinite a b),sub_eq_zero]
    exact eq_comm
  obtain ⟨a,ha⟩ := modeGramBijective.2 (testingDual hm)
  exact ⟨a,(he a).mpr ha,fun b hb => modeGramBijective.1 (((he b).mp hb).trans ha.symm)⟩

end P23081.V3

