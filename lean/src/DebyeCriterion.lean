import DebyeDouble
import SharpThreshold
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {a u c C γ : ℝ}

theorem NearLog.debye_profile (h : NearLog d b 0 (a-1) u c C) (ha : 0 < a) (γ : ℝ) :
    Comparable (A (beta d b) γ) (logWeight γ a) := by
  have hd : ∀ᶠ s in atTop, countB (beta d b) (2*s) ≤ 2^(1:ℝ)*countB (beta d b) s := by
    simpa only [Real.rpow_one] using (h.debye_double ha).mono (fun _ h => h.2.2)
  have hb := (h.cumulative (by norm_num) hd).1.chain (h.debye_count ha)
  have hy := (h.profiles γ).1
  have hi : Comparable (A (beta d b) γ) (ramp γ (H (beta d b))) :=
    ⟨hy.shift_cmp.2,hy.shift_cmp.1⟩
  have hh := ((hb.ramp γ).chain (ramp_powLog γ 0 a))
  rw [add_zero] at hh
  exact hi.chain (hh.chain ⟨(powLog_compare γ a).2,(powLog_compare γ a).1⟩)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : ℝ → V} {W : ℝ → ℝ} {L : ℝ}

theorem NearLog.debye_tail (h : NearLog 3 b 0 (a-1) u c C) (ha : 0 < a)
    (hg : -(3:ℝ) < γ) (hl : 1 < L) (hf : ContinuousOn F (Ioi 0)) (hw : Radial W) :
    Controls (boundedRatios 0 L F) (product γ b) W ↔ Below W (logWeight γ a) := by
  rw [h.upper_only hg hw hl hf,(h.debye_profile ha γ).test]

end P23081.V3

