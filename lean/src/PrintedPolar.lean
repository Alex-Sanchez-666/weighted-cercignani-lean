import PrintedPower
import SharpLogLaw
import PolarClass
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
structure PrintedPolar (d : ℕ) (b : ℝ → ℝ) (ν j : ℝ) : Prop where
  dim : 2 ≤ d
  meas : Measurable b
  nonneg : ∀ θ ∈ front, 0 ≤ b θ
  law : (ν = 0 ∧ j = 0 ∧ 0 < ∫ θ in front, polarWeight d b θ) ∨
    ((0 ≤ ν ∧ ν < 2) ∧ j = (if ν = 0 then 1 else 0) ∧
    ∃ u c C : ℝ, 0 < u ∧ u ≤ 1 ∧ 0 < c ∧ 0 < C ∧ nearBound d b ν u c C ∧
    IntegrableOn (polarWeight d b) (Ioc u (π/2)))

variable {b : ℝ → ℝ} {ν j γ H₀ : ℝ}

theorem PrintedPolar.sharp (h : PrintedPolar d b ν j) : SharpLaw d b ν j := by
  rcases h.law with ⟨hn,hj,hcut⟩ | ⟨hn,hj,u,c,C,hu,ht,hc,hC,hg,hi⟩
  · obtain ⟨ha,hf⟩ := angular_of_cutoff h.dim h.meas h.nonneg hcut
    exact ⟨ha,.inl ⟨hn,hj,hf⟩⟩
  have ha := angular_of_power h.dim h.meas h.nonneg hn hu ht hc hC hg hi
  exact ⟨ha.toAngular,.inr ⟨ha,hj⟩⟩

theorem PrintedPolar.polar (h : PrintedPolar d b ν j) : PolarClass d b ν := by
  rcases h.sharp.regimes with ⟨hn,-,hf⟩ | ⟨ha,-⟩
  · exact .inl ⟨hn,h.sharp.toAngular,hf⟩
  exact .inr ha

theorem PrintedPolar.main (h : PrintedPolar d b ν j) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (q : ℝ) :
    Controls {f : Density d | Gas H₀ f} (product γ b) (bracket q) ↔
    2 ≤ γ+ν ∧ q ≤ γ+ν-2 :=
  h.polar.sublevel_power hg h₀ q

end P23081.V3

