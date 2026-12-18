import NearLogProfiles
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b : ℝ → ℝ} {ν a u c C γ H₀ : ℝ}

lemma ramp_powLog (γ ν a : ℝ) :
    Comparable (ramp γ (powLog ν a)) (powLog (γ+ν) a) := by
  apply Comparable.same
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [ramp,powLog,powLog,Real.rpow_add hx,mul_assoc]

theorem Angular.logarithmic_criterion (h : Angular d b)
    (hj : Comparable (J (beta d b)) (powLog ν a))
    (hg : -(d:ℝ) < γ) (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (product γ b) (fun _ => 1) ↔
      2 < γ+ν ∨ 2 = γ+ν ∧ 0 ≤ a := by
  have hk : Comparable (K (beta d b) γ) (ramp γ (J (beta d b))) :=
    ⟨(h.profiles γ).2.shift_cmp.2,(h.profiles γ).2.shift_cmp.1⟩
  have he := (hk.chain (hj.ramp γ)).chain (ramp_powLog γ ν a)
  rw [h.strong hg h₀,ratio_iff,he.test,← powLog_zero,powLog_order]

theorem NearLog.borderline (h : NearLog d b ν a u c C) (hn : 0 < ν) (hu : ν < 2)
    (h₀ : 0 < H₀) :
    Controls {f : Density d | Gas H₀ f} (product (2-ν) b) (fun _ => 1) ↔ 0 ≤ a := by
  have hg : -(d:ℝ) < 2-ν := by linarith [show (0:ℝ) ≤ d by positivity]
  rw [h.logarithmic_criterion (h.profiles_at hn hu).2 hg h₀,sub_add_cancel]
  simp

end P23081.V3

