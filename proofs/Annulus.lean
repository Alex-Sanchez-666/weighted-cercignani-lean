import Moment
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace P23081
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V]

theorem annulusRange (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {a b : ℝ} (hab : a < b) (v : ℝ → V) (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ v x) (y : V) :
    (∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.support g ⊆ Ioo a b ∧
      Integrable (fun x => g x • v x) μ ∧ (∫ x, g x • v x ∂μ) = y) ↔
    ∀ m : V →L[ℝ] ℝ, (∀ x ∈ Ioo a b, m (v x) = 0) → m y = 0 := by
  constructor
  · rintro ⟨g,_,hs,hi,rfl⟩ m hm
    rw [← m.integral_comp_comm hi]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hx : g x = 0
    · simp [hx]
    simp [hm x (hs hx)]
  intro h
  let φ : ContDiffBump ((a+b)/2) := ⟨(b-a)/4,(b-a)/2,by linarith,by linarith⟩
  have inside (x : ℝ) : x ∈ Metric.ball ((a+b)/2) φ.rOut ↔ x ∈ Ioo a b := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt,mem_Ioo]
    change -((b-a)/2) < _ ∧ _ < (b-a)/2 ↔ _
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  let u := fun x => φ x • v x
  have hb : ContDiff ℝ ∞ (⇑φ) := φ.contDiff
  have hu : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Icc a b
    · exact hb.contDiffAt.smul (hv x hx)
    have hz : u =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with t ht
      have ht' : φ t = 0 := by
        by_contra hn
        apply ht
        apply Ioo_subset_Icc_self
        rw [← inside,← φ.support_eq]
        exact hn
      simp [u,ht']
    exact contDiffAt_const.congr_of_eventuallyEq hz
  have hc : HasCompactSupport u := φ.hasCompactSupport.smul_right
  obtain ⟨l,hl⟩ := (momentRange μ u hu.continuous hc y).mpr (by
    intro m hm
    apply h m
    intro x hx
    have he := hm x
    simp only [u,map_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (φ.pos_of_mem_ball ((inside x).mpr hx)).ne')
  refine ⟨fun x => l (u x) * φ x, (l.contDiff.comp hu).mul hb, ?_, ?_, ?_⟩
  · intro x hx
    apply (inside x).mp
    rw [← φ.support_eq]
    exact right_ne_zero_of_mul hx
  · simpa only [u,mul_smul] using gramInt μ u hu.continuous hc l
  · simpa only [u,mul_smul] using hl
end P23081
