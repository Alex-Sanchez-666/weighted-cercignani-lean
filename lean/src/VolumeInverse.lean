import TwoRegimes
import Mathlib.MeasureTheory.Measure.Hausdorff
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open scoped NNReal

theorem volume_lip {K : ℝ≥0} {f : Vel d → Vel d} {S : Set (Vel d)}
    (h : LipschitzOnWith K f S) :
    volume (f '' S) ≤ (K:ℝ≥0∞)^d * volume S := by
  let m := Module.finrank ℝ (Vel d)
  have hi := h.hausdorffMeasure_image_le (Nat.cast_nonneg (α:=ℝ) m)
  have he := Measure.isAddLeftInvariant_eq_smul (volume : Measure (Vel d))
    (Measure.hausdorffMeasure (m:ℝ))
  rw [he,Measure.smul_apply,Measure.smul_apply]
  rw [ENNReal.rpow_natCast,show (K:ℝ≥0∞)^m = (K:ℝ≥0∞)^d by simp [m]] at hi
  rw [mul_smul_comm]
  exact smul_le_smul_of_nonneg_left hi (zero_le _)

lemma volume_preimage_bound {K : ℝ≥0} {f : Vel d → Vel d} {S T : Set (Vel d)}
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ (K:ℝ) * dist (f x) (f y))
    (ht : ∀ x ∈ S, f x ∈ T) :
    volume S ≤ (K:ℝ≥0∞)^d * volume T := by
  have hi : InjOn f S := by
    intro x hx y hy he
    have hh := h x hx y hy
    rw [he,dist_self,mul_zero] at hh
    exact dist_le_zero.mp hh
  have hj := hi.leftInvOn_invFunOn
  have hl : LipschitzOnWith K (invFunOn f S) (f '' S) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hj hx,hj hy]
    exact h x hx y hy
  have hh := volume_lip hl
  rw [hj.image_image] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (measure_mono (image_subset_iff.mpr ht)) (zero_le _))

end P23081.V3

