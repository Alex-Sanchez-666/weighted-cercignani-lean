import MomentClassification
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b W : ℝ → ℝ} {γ ν j m L : ℝ}

def sandwich (m L : ℝ) := {f : Density 3 | Capped L f ∧ ∀ᵐ x, m * maxwell x ≤ f x}

lemma basic_radial : radialTests m L (fun _ => (0:ℝ)) ⊆ sandwich m L := by
  intro f hf
  obtain ⟨p,rfl,hc,hm,_⟩ := tests_in_ratios hf
  refine ⟨hc,?_⟩
  filter_upwards [hm] with x hx
  rw [tiltM,mul_comm m]
  exact mul_le_mul_of_nonneg_left hx (maxwell_pos x).le

theorem SharpLaw.unconstrained (h : SharpLaw 3 b ν j) (hg : -(3:ℝ) < γ)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (q a : ℝ) :
    Controls (sandwich m L) (product γ b) (logWeight q a) ↔
      q < γ+ν ∨ q = γ+ν ∧ a ≤ j :=
  h.threshold hg hm hm' hl continuousOn_const basic_radial (fun _ hf => hf.1) q a

theorem Angular.capped_criterion (h : Angular 3 b) (hg : -(3:ℝ) < γ) (hw : Radial W)
    (hl : 1 < L) :
    Controls {f : Density 3 | Capped L f} (product γ b) W ↔ Below W (A (beta 3 b) γ) :=
  h.angular_tail (F:=fun _ => (0:ℝ)) hg hw (by norm_num : (0:ℝ) < 1/2) (by norm_num) hl
    continuousOn_const (fun {_} hf => (basic_radial hf).1) (fun _ hf => hf)

theorem Angular.capped_moments (h : Angular 3 b) (hg : -(3:ℝ) < γ) (hw : Radial W)
    (hl : 1 < L) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : ℝ → V} (ha : MomentProfiles F) :
    Controls (momentRatios 0 L F) (product γ b) W ↔ Below W (A (beta 3 b) γ) := by
  rw [exact_moments ha]
  exact h.upper_only hg hw hl (physical_profiles ha.1).1.continuousOn

end P23081.V3

