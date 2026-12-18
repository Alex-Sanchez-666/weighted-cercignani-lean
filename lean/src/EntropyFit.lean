import PhiSplit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure Fits (W P Q D : ℝ → ℝ) (γ k : ℝ) : Prop where
  pos : 0 < k
  base : ∀ x : ℝ, 0 ≤ x → W x * D (max 1 x) ≤ k * P (max 1 x)
  tail : ∀ x : ℝ, 0 ≤ x → W x * (max 1 x)^2 ≤ k * Q (max 1 x)
  spike : ∀ x : ℝ, 0 ≤ x → W x ≤ k * (max 1 x)^γ

variable {W P Q D : ℝ → ℝ} {γ k A R : ℝ} {f g : Vel d → ℝ}
def entropyDensity (f : Vel d → ℝ) (v : Vel d) :=
  maxwell v * phi (f v / maxwell v)

lemma Fits.density (fit : Fits W P Q D γ k) (hw : ∀ x, 0 ≤ x → 0 ≤ W x)
    (h : RatioBound f g R A D) (hD : ∀ s, 1 ≤ s → 1 ≤ D s) (hA : 2 ≤ A)
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (v : Vel d) :
    W ‖v‖ * entropyDensity f v ≤
      4 * coreFee d A R * k * (P (max 1 ‖v‖) * (deviation f v)^2) +
      coreFee d A R * k * (Q (max 1 ‖v‖) * (distant g R v * f v)) +
      k * ((max 1 ‖v‖)^γ * (f v * logFee A (f v))) := by
  have hs : 0 ≤ coreFee d A R := by linarith [core_large d hA R]
  have hx := hf v
  have hn := logFee_pos hA (f v)
  have hm := distant_pos hg R v
  refine (mul_le_mul_of_nonneg_left (h.phi_split hD hA hf hg v) (hw _ (norm_nonneg _))).trans ?_
  rw [mul_add,mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_

  · have ht := mul_le_mul_of_nonneg_right (fit.base _ (norm_nonneg v))
      (show 0 ≤ 4*coreFee d A R * (deviation f v)^2 by positivity)
    linarith only [ht]
  · have ht := mul_le_mul_of_nonneg_right (fit.tail _ (norm_nonneg v))
      (show 0 ≤ coreFee d A R * (distant g R v * f v) by positivity)
    linarith only [ht]
  · rw [← mul_assoc k]
    exact mul_le_mul_of_nonneg_right (fit.spike _ (norm_nonneg v)) (by positivity)

lemma hotSlice_ofReal (f g : Vel d → ℝ) (hg : ∀ v, 0 ≤ g v) (R : ℝ) (v : Vel d) :
    ENNReal.ofReal (distant g R v * f v) = hotSlice f R g v := by
  by_cases h : R < ‖v‖
  · simp [hotSlice,distant,tailFn,h,dens,ENNReal.ofReal_mul (hg v)]
  · simp [hotSlice,distant,tailFn,h]

lemma spikeField_ofReal (γ : ℝ) (f : Vel d → ℝ) (A : ℝ) (v : Vel d) :
    ENNReal.ofReal ((max 1 ‖v‖)^γ * (f v * logFee A (f v))) = spikeField γ f A v := by
  rw [ENNReal.ofReal_mul (by positivity)]
  by_cases h : A < f v <;> simp [spikeField,h,logFee]

end P23081.V3

