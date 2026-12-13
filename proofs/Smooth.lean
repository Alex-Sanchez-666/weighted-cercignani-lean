import Moment
import Algebra
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace P23081
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V]
noncomputable def χ : ContDiffBump (5/2 : ℝ) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩

theorem inside (x : ℝ) : x ∈ Metric.ball (5/2 : ℝ) χ.rOut ↔ x ∈ Ioo (2:ℝ) 3 := by
  rw [Metric.mem_ball,Real.dist_eq,abs_lt,mem_Ioo]
  change -(1/2:ℝ) < _ ∧ _ < 1/2 ↔ _
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem smoothRange (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (v : ℝ → V) (hv : ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ v x) (y : V)
    (h : ∀ m : V →L[ℝ] ℝ, (∀ x ∈ Ioo (2:ℝ) 3, m (v x) = 0) → m y = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.support g ⊆ Ioo (2:ℝ) 3 ∧
      Integrable (fun x => g x • v x) μ ∧ (∫ x, g x • v x ∂μ) = y := by
  let u := fun x => χ x • v x
  have hb : ContDiff ℝ ∞ (⇑χ) := χ.contDiff
  have hu : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x
    · exact hb.contDiffAt.smul (hv x hx)
    have hz : u =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds (show x < 2 by linarith)] with t ht
      have ht' : χ t = 0 := χ.zero_of_le_dist (by
        rw [Real.dist_eq]
        change (1/2:ℝ) ≤ _
        linarith [neg_le_abs (t-5/2)])
      simp [u,ht']
    exact contDiffAt_const.congr_of_eventuallyEq hz
  have hc : HasCompactSupport u := χ.hasCompactSupport.smul_right
  obtain ⟨l,hl⟩ := (momentRange μ u hu.continuous hc y).mpr (by
    intro m hm
    apply h m
    intro x hx
    have he := hm x
    simp only [u,map_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (χ.pos_of_mem_ball ((inside x).mpr hx)).ne')
  refine ⟨fun x => l (u x) * χ x, (l.contDiff.comp hu).mul hb, ?_, ?_, ?_⟩
  · intro x hx
    apply (inside x).mp
    rw [← χ.support_eq]
    exact right_ne_zero_of_mul hx
  · simpa only [u,mul_smul] using gramInt μ u hu.continuous hc l
  · simpa only [u,mul_smul] using hl
end P23081
