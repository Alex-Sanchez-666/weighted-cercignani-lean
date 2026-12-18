import FisherLinear
import FisherLandau
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {F G : Phase d → ℝ} {a γ : ℝ} {f g h : Density d} {A B : ℝ≥0∞}

lemma fisher_trio {c : ℝ} (hf : PositiveC1 f) (hg : PositiveC1 g) (hh : PositiveC1 h)
    (hc : 0 < c) (hc' : c ≤ 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hff : FisherBound γ f f 0) (hgg : FisherBound γ g g 0) (hhh : FisherBound γ h h 0)
    (hfg : FisherBound γ f g A) (hgf : FisherBound γ g f A)
    (hfh : FisherBound γ f h A) (hhf : FisherBound γ h f A)
    (hgh : FisherBound γ g h A) (hhg : FisherBound γ h g A) :
    FisherBound γ (trio (c • f) g h a) (trio (c • f) g h a) (6 * ENNReal.ofReal a * A) := by
  have hU := hg.add hh
  have hV := hf.scale hc
  have hW := hU.scale ha
  have h₀ : FisherBound γ (c • f) (c • f) 0 := by
    simpa using (hff.left_scale hf hf hc).right_scale hf hV hc
  have h₁ : FisherBound γ (c • f) (a • (g+h)) (ENNReal.ofReal a * (A+A)) := by
    have hz := (hfg.right_sum hfh hg hh hf).right_scale hU hf ha
    exact (hz.left_scale hf hW hc).mono (mul_le_of_le_one_left (zero_le _)
      (ENNReal.ofReal_le_one.mpr hc'))
  have h₂ : FisherBound γ (a • (g+h)) (c • f) (ENNReal.ofReal a * (A+A)) := by
    have hz := (hgf.left_sum hhf hg hh hf).left_scale hU hf ha
    exact (hz.right_scale hf hW hc).mono (mul_le_of_le_one_left (zero_le _)
      (ENNReal.ofReal_le_one.mpr hc'))
  have h₃ : FisherBound γ (a • (g+h)) (a • (g+h)) (ENNReal.ofReal a * (A+A)) := by
    have hz := (hgg.right_sum hgh hg hh hg).left_sum
      (hhg.right_sum hhh hg hh hh) hg hh hU
    rw [zero_add,add_zero] at hz
    exact ((hz.right_scale hU hU ha).left_scale hU hW ha).mono
      (mul_le_of_le_one_left (zero_le _) (ENNReal.ofReal_le_one.mpr ha'))
  exact ((h₀.right_sum h₁ hV hW hV).left_sum (h₂.right_sum h₃ hV hW hW)
    hV hW (hV.add hW)).mono (le_of_eq (by ring))

end P23081.V3

