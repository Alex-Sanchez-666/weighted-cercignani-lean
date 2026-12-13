import Annulus
import Witness
open MeasureTheory Set
open scoped ContDiff
namespace P23081

def RationalOn (w : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ α β δ : ℝ, ∀ r ∈ Ioo a b, (1-δ*r^2)*w r = α+β*r^2

noncomputable def tests (w : ℝ → ℝ) (r : ℝ) : Six :=
  vec 1 (r^2) (r^2*w r) 0 (w r) 0

def admissible (μ : Measure ℝ) (a b : ℝ) (w g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ Function.support g ⊆ Ioo a b ∧
  Integrable (fun r => g r • tests w r) μ

theorem scalarMoment (μ : Measure ℝ) {a b : ℝ} {w g : ℝ → ℝ}
    (h : admissible μ a b w g) (i : Fin 6) :
    (∫ r, g r * tests w r i ∂μ) = (∫ r, g r • tests w r ∂μ) i :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).integral_comp_comm h.2.2

theorem rationalObstruction (μ : Measure ℝ) {a b : ℝ} {w g : ℝ → ℝ}
    (h : admissible μ a b w g) (hr : RationalOn w a b)
    (hc : ∀ i ∈ ({0,1,2} : Set (Fin 6)), (∫ r, g r • tests w r ∂μ) i = 0) :
    (∫ r, g r * w r ∂μ) = 0 := by
  obtain ⟨α,β,δ,hh⟩ := hr
  let p := fun i : Fin 6 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i
  let m := p 4 - α • p 0 - β • p 1 - δ • p 2
  have he : m (∫ r, g r • tests w r ∂μ) = 0 := by
    rw [← m.integral_comp_comm h.2.2]
    apply integral_eq_zero_of_ae
    filter_upwards with r
    by_cases hz : g r = 0
    · simp [hz]
    rw [map_smul]
    change g r * (w r-α*1-β*r^2-δ*(r^2*w r)) = 0
    linear_combination g r * hh r (h.2.1 hz)
  let y := ∫ r, g r • tests w r ∂μ
  change y 4 - α*y 0 - β*y 1 - δ*y 2 = 0 at he
  change (∫ r, g r * tests w r 4 ∂μ) = 0
  rw [scalarMoment μ h]
  have h0 : y 0 = 0 := hc 0 (by simp)
  have h1 : y 1 = 0 := hc 1 (by simp)
  have h2 : y 2 = 0 := hc 2 (by simp)
  simpa [h0,h1,h2] using he

theorem rationalWitness (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {a b : ℝ} (hab : a < b) {w : ℝ → ℝ} (hw : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ w r)
    (hr : ¬ RationalOn w a b) :
    ∃ g, admissible μ a b w g ∧ (∫ r, g r • tests w r ∂μ) = vec 0 0 0 0 1 0 := by
  have hv (r : ℝ) (hx : r ∈ Icc a b) : ContDiffAt ℝ ∞ (tests w) r := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i
    · exact contDiffAt_const (c := (1:ℝ))
    · exact contDiffAt_id.pow 2
    · exact (contDiffAt_id.pow 2).mul (hw r hx)
    · exact contDiffAt_const (c := (0:ℝ))
    · exact hw r hx
    · exact contDiffAt_const (c := (0:ℝ))
  obtain ⟨g,hg,hs,hi,he⟩ := (annulusRange μ hab (tests w) hv (vec 0 0 0 0 1 0)).mpr (by
    intro m hm
    obtain ⟨A,B,C,D,E,F,h⟩ := decompose m
    rw [h]
    simp only [mul_zero,mul_one,add_zero,zero_add]
    by_contra hn
    apply hr
    refine ⟨-A/E,-B/E,-C/E,?_⟩
    intro r hx
    have ht := hm r hx
    rw [tests,h] at ht
    field_simp
    nlinarith)
  exact ⟨g,⟨hg,hs,hi⟩,he⟩
end P23081
