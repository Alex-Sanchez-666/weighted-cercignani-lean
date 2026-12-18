import MaxwellSchwartz
open MeasureTheory Real Filter Topology
open scoped ContDiff SchwartzMap
namespace P23081
variable {h : R3 → ℝ}

noncomputable def tangentDensity (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    𝓢(R3, ℝ) :=
  (show HasCompactSupport (fun x => M x*h x) from hc.mul_left).toSchwartzMap
    (maxwellSmooth.mul hs)

noncomputable def schwartzDensity (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (e : ℝ) :
    𝓢(R3, ℝ) := schwartzMaxwell + e • tangentDensity hs hc

theorem schwartzDensityApply (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (e : ℝ) (x : R3) :
    schwartzDensity hs hc e x = M x*perturb h e x := by
  change M x+e*(M x*h x) = _
  unfold perturb
  ring

theorem schwartzDistance (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (e : ℝ) (k n : ℕ) :
    SchwartzMap.seminorm ℝ k n (schwartzDensity hs hc e - schwartzMaxwell) =
    |e| *SchwartzMap.seminorm ℝ k n (tangentDensity hs hc) := by
  rw [schwartzDensity,add_sub_cancel_left,map_smul_eq_mul,Real.norm_eq_abs]

theorem schwartzLimit (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Tendsto (schwartzDensity hs hc) (𝓝 0) (𝓝 schwartzMaxwell) := by
  have ht : Continuous (schwartzDensity hs hc) := by unfold schwartzDensity; fun_prop
  simpa only [schwartzDensity,zero_smul,add_zero] using ht.tendsto 0

theorem schwartzUniform (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (k n : ℕ) :
    ∃ C : ℝ, ∀ e : ℝ, |e| ≤ 1 → ∀ x : R3,
      ‖x‖^k * ‖iteratedFDeriv ℝ n (fun y => M y*perturb h e y) x‖ ≤ C := by
  let p : Seminorm ℝ 𝓢(R3, ℝ) := SchwartzMap.seminorm ℝ k n
  refine ⟨p schwartzMaxwell+p (tangentDensity hs hc),fun e he x => ?_⟩
  have ha := SchwartzMap.le_seminorm ℝ k n (schwartzDensity hs hc e) x
  rw [show (⇑(schwartzDensity hs hc e)) = fun y => M y*perturb h e y from
    funext (schwartzDensityApply hs hc e)] at ha
  refine ha.trans ((map_add_le_add p _ _).trans (add_le_add le_rfl ?_))
  rw [map_smul_eq_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (apply_nonneg _ _) he

theorem SphereWitness.schwartz {k a b : ℝ} {g : ℝ → ℝ} (hw : SphereWitness k a b g) :
    ∃ F : ℝ → 𝓢(R3, ℝ), (∀ e x, F e x = density g e x) ∧
      Tendsto F (𝓝 0) (𝓝 schwartzMaxwell) :=
  ⟨schwartzDensity hw.1 hw.2.1,schwartzDensityApply hw.1 hw.2.1,schwartzLimit hw.1 hw.2.1⟩
end P23081
