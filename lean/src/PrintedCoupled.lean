import PrintedFloor
import ExponentialCriterion
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def DyadComparable (P : ℝ → ℝ) := ∃ C : ℝ, 1 ≤ C ∧ dyad P C

variable {b : Kernel} {γ η H₀ a M : ℝ} {W : ℝ → ℝ}

theorem PrintedFloor.profile (h : PrintedFloor d b)
    (hA : DyadComparable (rawA d b γ)) : Profile (rawA d b γ) :=
  ⟨h.floor.law.rawA_meas γ,fun _ hx =>
     (h.floor.law.raw_pos γ (zero_lt_one.trans_le hx)).1,hA⟩

theorem PrintedFloor.ordinary (h : PrintedFloor d b)
    (hg : -(d:ℝ) < γ) (hA : DyadComparable (rawA d b γ)) (hK : DyadComparable (rawK d b γ))
    (hw : Radial W) (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (coupled γ b) W ↔
    positiveRatio (rawK d b γ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → W R ≤ C*(rawK d b γ R/R^2) :=
  h.floor.ordinary hg (h.profile hA) ⟨h.floor.law.rawK_meas γ,fun _ hx =>
    (h.floor.law.raw_pos γ (zero_lt_one.trans_le hx)).2,hK⟩ hw h₀

theorem PrintedFloor.exponential (h : PrintedFloor d b)
    (hg : -(d:ℝ) < γ) (hA : DyadComparable (rawA d b γ))
    (hQ : DyadComparable (rawQ d b (momentCost η) γ)) (hw : Radial W) (h₀ : 0 < H₀)
    (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2) (hcap : η = 2 → a < 1/2)
    (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M) :
    Controls {f : Density d | expGas H₀ a η M f} (coupled γ b) W ↔
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → W R ≤ C*(rawQ d b (momentCost η) γ R/R^2) :=
  h.floor.exponential hg (h.profile hA)
    ⟨(moment_charge _ _ _).raw_meas h.floor.law γ,fun x h1 =>
      ((h.floor.law.each x (zero_lt_one.trans_le h1)).moment_profile γ he hu).pos x h1,hQ⟩
    hw h₀ hx he hu hcap hM

end P23081.V3

