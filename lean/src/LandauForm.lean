import UniformBoltzmann
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open scoped ContDiff

abbrev LandField (d : ℕ) := Fin d → Fin d → Phase d → ℝ
def away (d : ℕ) := {p : Phase d | 0 < radius p}
lemma away_open (d : ℕ) : IsOpen (away d) := isOpen_lt continuous_const radius_cont

def unitCoord (i : Fin d) : Vel d := EuclideanSpace.single i 1
def relCoord (i : Fin d) : Phase d := (unitCoord i,-unitCoord i)
def generator (i j : Fin d) (p : Phase d) : Phase d :=
  (p.1-p.2) i • relCoord j - (p.1-p.2) j • relCoord i
def classicalField (F : Phase d → ℝ) : LandField d :=
  fun i j p => fderiv ℝ F p (generator i j p)

structure LandRep (F : Phase d → ℝ) (H : LandField d) : Prop where
  meas : ∀ i j, Measurable (H i j)
  loc : ∀ i j, LocallyIntegrableOn (H i j) (away d)
  diag : ∀ i j p, radius p = 0 → H i j p = 0
  skew : ∀ i j p, H i j p = -H j i p
  weak : ∀ i j (φ : Phase d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ away d →
    (∫ p, F p * classicalField φ i j p) = -(∫ p, H i j p * φ p)

def fieldCost (H : LandField d) (p : Phase d) :=
  ∑ i, ∑ j, ENNReal.ofReal ((H i j p)^2)

def landCost (γ : ℝ) (H : LandField d) :=
  ∫⁻ p, kinetic γ (radius p) * fieldCost H p

def landau (γ : ℝ) (f : Density d) :=
  ⨅ H : LandField d, ⨅ _ : LandRep (rootPair f) H, landCost γ H / 2

variable {F : Phase d → ℝ} {H : LandField d}

@[fun_prop] lemma generator_cont (i j : Fin d) : Continuous (generator i j) := by
  unfold generator; fun_prop

lemma LandRep.field_meas (h : LandRep F H) : Measurable (fieldCost H) := by
  have := h.meas
  unfold fieldCost
  exact Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => ((h.meas i j).pow_const _).ennreal_ofReal

lemma fieldCost_part (H : LandField d) (p : Phase d) (i j : Fin d) :
    ENNReal.ofReal ((H i j p)^2) ≤ fieldCost H p := by
  unfold fieldCost
  calc
    _ ≤ ∑ k, ENNReal.ofReal ((H i k p)^2) :=
      Finset.single_le_sum (f:=fun k => ENNReal.ofReal ((H i k p)^2))
        (fun _ _ => zero_le _) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f:=fun l => ∑ k, ENNReal.ofReal ((H l k p)^2))
        (fun _ _ => zero_le _) (Finset.mem_univ i)

end P23081.V3

