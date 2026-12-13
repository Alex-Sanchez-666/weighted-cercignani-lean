import Necessary
import RadialMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace P23081

noncomputable def powerW (q r : ℝ) := (1+r)^q
theorem powerAnalytic (q : ℝ) : AnalyticOnNhd ℝ (powerW q) (Ioi 0) := by
  intro r hr
  have ha : AnalyticAt ℝ (fun x : ℝ => 1+x) r := analyticAt_const.add analyticAt_id
  have hp : 0 < r := hr
  have hb := ((ha.log (by linarith)).mul (analyticAt_const (v := q))).rexp
  apply hb.congr
  filter_upwards [lt_mem_nhds hp] with x hx
  exact (rpow_def_of_pos (by linarith : 0 < 1+x) q).symm

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def represented (A : ℝ → V) (w : ℝ → ℝ) :=
  ∃ m : V →L[ℝ] ℝ, ∀ r > 0, m (A r) = w r

def profiles (A : ℝ → V) : Set (R3 → ℝ) :=
  {f | ∃ m : V →L[ℝ] ℝ, ∀ x : R3, x ≠ 0 → f x = m (A ‖x‖)}

theorem analyticExtension {A : ℝ → V} (ha : AnalyticOnNhd ℝ A (Ioi 0))
    (m : V →L[ℝ] ℝ) (h : ∀ r ∈ Ioo (1:ℝ) 2, m (A r) = 0) :
    ∀ r > 0, m (A r) = 0 := by
  have hf : AnalyticOnNhd ℝ (m ∘ A) (Ioi 0) := fun x hx => (m.analyticAt (A x)).comp (ha x hx)
  have he : (m ∘ A) =ᶠ[𝓝 (3/2:ℝ)] (fun _ => 0) :=
    (isOpen_Ioo.eventually_mem (by norm_num : (3/2:ℝ) ∈ Ioo 1 2)).mono h
  exact fun r hr => hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (isPreconnected_Ioi) (by norm_num : (3/2:ℝ) ∈ Ioi 0) he hr

variable [FiniteDimensional ℝ V] [CompleteSpace V]

theorem analyticWitness {A : ℝ → V} (ha : AnalyticOnNhd ℝ A (Ioi 0))
    {q : ℝ} (hn : ¬ represented A (powerW q)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.support g ⊆ Ioo (1:ℝ) 2 ∧
      (∀ m : V →L[ℝ] ℝ, (∫ r, g r*m (A r) ∂μR) = 0) ∧
      (∫ r, g r*powerW q r ∂μR) = 1 := by
  let v := fun r => (A r,powerW q r)
  have hv : AnalyticOnNhd ℝ v (Ioi 0) := fun x hx => (ha x hx).prod (powerAnalytic q x hx)
  obtain ⟨g,hg,hs,hi,hm⟩ := (annulusRange μR (by norm_num : (1:ℝ)<2) v
    (fun r hr => (hv r (show 0 < r by linarith [hr.1])).contDiffAt) (0,1)).mpr (by
      intro m h
      by_contra he
      have ht := analyticExtension hv m h
      apply hn
      refine ⟨(- (m (0,1))⁻¹) • (m.comp (ContinuousLinearMap.inl ℝ V ℝ)),?_⟩
      intro r hr
      have heq := ht r hr
      rw [show v r = (A r,(0:ℝ)) + powerW q r • ((0,1):V × ℝ) by simp [v],
        map_add,map_smul,smul_eq_mul] at heq
      change -(m (0,1))⁻¹ * m (A r,0) = powerW q r
      rw [show m (A r,0) = -(powerW q r*m (0,1)) by linarith]
      field_simp)
  refine ⟨g,hg,hs,?_,?_⟩
  · intro m
    have h := (m.comp (ContinuousLinearMap.fst ℝ V ℝ)).integral_comp_comm hi
    rw [hm] at h
    simpa [v] using h
  · have h := (ContinuousLinearMap.snd ℝ V ℝ).integral_comp_comm hi
    rw [hm] at h
    simpa [v] using h
end P23081
