import Criterion
import Entropy
open MeasureTheory Real Filter Set Topology
open scoped ContDiff
namespace P23081
noncomputable def functional (μ : Measure ℝ) (w g : ℝ → ℝ) (e : ℝ) :=
  ∫ r, w r * cost (e*g r) ∂μ

theorem variableWeight (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    {a b : ℝ} {w g : ℝ → ℝ} (h : admissible μ a b w g)
    (hw : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ w r) (hp : ∀ r ∈ Ioo a b, 0 < w r) :
    ∀ᶠ e in 𝓝 (0:ℝ), e*(∫ r, g r*w r ∂μ) ≤ functional μ w g e ∧
      functional μ w g e ≤ e*(∫ r, g r*w r ∂μ) + e^2*(∫ r, w r*g r^2 ∂μ) := by
  have hg := h.1.continuous
  have hz (r : ℝ) (hr : r ∉ Icc a b) : g r = 0 := by
    by_contra hn
    exact hr (Ioo_subset_Icc_self (h.2.1 hn))
  have hc := HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) hz
  obtain ⟨H,hH⟩ := hc.exists_bound_of_continuous hg
  have ht : Tendsto (fun e : ℝ => |e| * H) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).abs.tendsto.mul_const H
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with e he
  have he' (x : ℝ) : 0 < 1+e*g x := by
    have hh := hH x
    rw [Real.norm_eq_abs] at hh
    have hu : |e*g x| < 1 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_lt he
    linarith [(abs_lt.mp hu).1]
  have hi (f : ℝ → ℝ) (hf : Continuous (fun x => f (g x))) (hf0 : f 0 = 0) :
      Integrable (fun r => w r * f (g r)) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Icc a b
      · exact (hw x hx).continuousAt.mul hf.continuousAt
      apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with r hr
      simp [hz r hr,hf0]
    · exact HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) (fun r hr => by simp [hz r hr,hf0])
  have hi' := hi (fun t => cost (e*t)) (by
    have h₁ : Continuous (fun x => 1+e*g x) := continuous_const.add (continuous_const.mul hg)
    exact h₁.mul (h₁.log fun x => (he' x).ne')) (by simp [cost])
  have h₁ := hi id hg rfl
  have h₂ := hi (fun t => t^2) (hg.pow 2) (by norm_num)
  simp only [id_eq] at h₁
  simp_rw [mul_comm (g _) (w _)]
  unfold functional
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h₁.const_mul e) (h₂.const_mul (e^2))]
  constructor
  · apply integral_mono (h₁.const_mul e) hi'
    intro r
    by_cases hr : g r = 0
    · simp [hr,cost]
    dsimp
    nlinarith [mul_le_mul_of_nonneg_left (sandwich (he' r)).1 (hp r (h.2.1 hr)).le]
  · apply integral_mono hi' ((h₁.const_mul e).add (h₂.const_mul (e^2)))
    intro r
    by_cases hr : g r = 0
    · simp [hr,cost]
    dsimp
    nlinarith [mul_le_mul_of_nonneg_left (sandwich (he' r)).2 (hp r (h.2.1 hr)).le]

theorem firstVariation (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    {a b : ℝ} {w g : ℝ → ℝ} (h : admissible μ a b w g)
    (hw : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ w r) (hp : ∀ r ∈ Ioo a b, 0 < w r) :
    HasDerivAt (functional μ w g) (∫ r, g r*w r ∂μ) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  let B := ∫ r, w r*g r^2 ∂μ
  have ht : Tendsto (fun e : ℝ => |e| * B) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).abs.tendsto.mul_const B
  have hz : functional μ w g 0 = 0 := by simp [functional,cost]
  filter_upwards [variableWeight μ h hw hp,ht.eventually (gt_mem_nhds hc)] with e he hu
  simp only [zero_add,hz,sub_zero,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr he.1)]
  have he' : functional μ w g e ≤ e*(∫ r, g r*w r ∂μ) + e^2*B := he.2
  have hl := mul_le_mul_of_nonneg_right (le_of_lt hu) (abs_nonneg e)
  change |e| * B * |e| ≤ c * |e| at hl
  rw [mul_right_comm,abs_mul_abs_self] at hl
  linarith

theorem criterion (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ w r) (hp : ∀ r ∈ Ioo a b, 0 < w r) :
    (∀ g, admissible μ a b w g →
      (∀ i ∈ ({0,1,2} : Set (Fin 6)), (∫ r, g r • tests w r ∂μ) i = 0) →
      HasDerivAt (functional μ w g) 0 0) ↔ RationalOn w a b := by
  constructor
  · intro hall
    by_contra hn
    obtain ⟨g,hg,hm⟩ := rationalWitness μ hab hw hn
    have hc := hall g hg (by
      intro i hi
      rw [hm]
      simp only [mem_insert_iff,mem_singleton_iff] at hi
      rcases hi with rfl|rfl|rfl <;> rfl)
    have he := hc.unique (firstVariation μ hg hw hp)
    change (0:ℝ) = (∫ r, g r * tests w r 4 ∂μ) at he
    rw [scalarMoment μ hg,hm] at he
    exact zero_ne_one he
  · intro hr g hg hc
    have hd := firstVariation μ hg hw hp
    rw [rationalObstruction μ hg hr hc] at hd
    exact hd
end P23081
