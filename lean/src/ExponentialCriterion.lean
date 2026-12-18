import ExponentialOnly
import StrongAngular
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : Kernel} {p W : ℝ → ℝ} {γ η a H₀ M : ℝ}

theorem AngularFloor.exponential (ha : AngularFloor d b)
    (hg : -(d:ℝ) < γ) (hA : Profile (rawA d b γ))
    (hQ : Profile (rawQ d b (momentCost η) γ)) (hw : Radial W) (h₀ : 0 < H₀)
    (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2) (hcap : η = 2 → a < 1/2)
    (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M) :
    Controls {f : Density d | expGas H₀ a η M f} (coupled γ b) W ↔
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → W R ≤ C*(rawQ d b (momentCost η) γ R/R^2) := by
  rw [← single_scale hw hQ]
  exact ⟨ha.law.exponential_only ha.bounded hg hQ hw h₀ hx he hu hcap hM,
    fun h => ha.exp_suffices hA hQ hw hx he hu h H₀ M⟩

theorem Angular.expo_iff (ha : Angular d p) (hg : -(d:ℝ) < γ)
    (hw : Radial W) (h₀ : 0 < H₀)
    (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2) (hcap : η = 2 → a < 1/2)
    (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M) :
    Controls {f : Density d | expGas H₀ a η M f} (product γ p) W ↔
    Below W (gain (beta d p) γ η) := by

  refine ⟨?_,fun h => ha.expo_suffices hw hx he hu h H₀ M⟩
  intro h
  obtain ⟨C,hC,hc⟩ := ha.family.exponential_only ha.bounded hg (ha.moment_profile γ he hu)
    hw h₀ hx he hu hcap hM h
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,eventually_gt_atTop (0:ℝ)] with R hr hs
  rw [quotient_gain _ _ _ _ hs] at hr
  exact hr

theorem Angular.expo (ha : Angular d p) (hg : -(d:ℝ) < γ)
    (hw : Radial W) (h₀ : 0 < H₀)
    (hx : 0 < a) (he : 0 < η) (hu : η ≤ 2) (hcap : η = 2 → a < 1/2)
    (hM : moment a η (maxwell (d:=d)) < ENNReal.ofReal M) :
    Controls {f : Density d | expGas H₀ a η M f} (product γ p) W ↔
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → W R ≤ C*gain (beta d p) γ η R := by
  constructor
  · intro h
    have hQ := ha.moment_profile γ he hu
    have hi := ha.family.exponential_only ha.bounded hg hQ hw h₀ hx he hu hcap hM h
    obtain ⟨C,hC,hc⟩ := hw.global hQ hi
    refine ⟨C,hC,?_⟩
    intro R hr
    have hs := hc R (zero_le_one.trans hr)
    rw [max_eq_right hr,quotient_gain _ _ _ _ (zero_lt_one.trans_le hr)] at hs
    exact hs
  rintro ⟨C,hC,hc⟩
  exact ha.expo_suffices hw hx he hu ⟨C,hC,(eventually_ge_atTop (1:ℝ)).mono hc⟩ H₀ M

end P23081.V3

