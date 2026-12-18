import HeatNarrow
import HeatCore
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
def SmoothGas (H₀ : ℝ) (f : Density d) :=
  Gas H₀ f ∧ (∀ x, 0 < f x) ∧ ContDiff ℝ ⊤ f ∧
    ∀ n : ℕ, Integrable (fun x => ‖x‖^n * f x)

def HeatFailure (d : ℕ) (B : Kernel) (H₀ q : ℝ) (α : ℝ → ℝ) :=
  (∀ᶠ R in atTop, SmoothGas H₀ (heatTest (d:=d) (α R) R)) ∧
  ∀ k : ℝ, 0 < k → ∀ᶠ R in atTop,
    diss (d:=d) B (heatTest (α R) R) <
      ENNReal.ofReal k * entropy (bracket q) (heatTest (d:=d) (α R) R)

variable {γ ν H₀ q ε : ℝ} {b α : ℝ → ℝ}

lemma HeatPath.smooth (h : HeatPath α ε) (hd : 2 ≤ d)
    (h₀ : 0 < H₀) (hc : coldCap d ε < H₀) :
    ∀ᶠ R in atTop, SmoothGas H₀ (heatTest (d:=d) (α R) R) := by
  haveI : NeZero d := ⟨by omega⟩
  filter_upwards [h.in_class hd h₀ hc,h.test] with R hR hh
  exact ⟨hR,hh.regular⟩

theorem HeatAngular.rare_failure (h : HeatAngular d b ν) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (hq : γ+ν-2 < q) :
    HeatFailure d (product γ b) H₀ q rareShare :=
  ⟨rare_path.smooth h.dim h₀ (by simpa [coldCap] using h₀),fun _ hk => h.rare_diss hg hq hk⟩

theorem HeatAngular.bulk_failure (h : HeatAngular d b ν) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (hk : γ+ν < 2) :
    ∃ ε ∈ Ioo (0:ℝ) (1/2), ∀ q, HeatFailure d (product γ b) H₀ q (bulkShare ε) := by
  haveI : NeZero d := ⟨by have := h.dim; omega⟩
  obtain ⟨ε,he,hc⟩ := small_fraction d h₀
  refine ⟨ε,he,fun q => ⟨(bulk_path he).smooth h.dim h₀ hc,?_⟩⟩
  intro k ht
  obtain ⟨c,hc',hh⟩ := (bulk_path he).core (d:=d) he.1 q
  have hp : 0 < ENNReal.ofReal k * ENNReal.ofReal c := by positivity
  filter_upwards [hh,(h.bulk_diss hg he hk).eventually (gt_mem_nhds hp)] with R hr hR
  exact lt_of_lt_of_le hR (mul_le_mul_of_nonneg_left hr (zero_le _))
end P23081.V3

