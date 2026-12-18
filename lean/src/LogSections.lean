import VisibleIntegrals
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν a s u c C : ℝ} {b g : ℝ → ℝ}

structure NearLog (d : ℕ) (b : ℝ → ℝ) (ν a u c C : ℝ) : Prop extends Angular d b where
  range : u ∈ Ioo (0:ℝ) 1
  low : 0 < c
  high : 0 < C
  compare : ∀ θ ∈ Ioc (0:ℝ) u,
    c * nearPower ν a θ ≤ polarWeight d b θ ∧ polarWeight d b θ ≤ C * nearPower ν a θ

def segmentCost (g F : ℝ → ℝ) (s u : ℝ) := ∫ θ in Ioc s⁻¹ u, g θ * F θ

lemma near_int (ν a : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hs : u⁻¹ < s) :
    IntegrableOn (nearPower ν a) (Icc s⁻¹ u) := by
  have hc : ContinuousOn (nearPower ν a) (uIcc s⁻¹ u) := fun x hx =>
    (nearPower_cont ν a (cutInt_domain hu hs hx)).continuousWithinAt
  exact (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hc.intervalIntegrable.1

lemma modelCount_eq (ν a : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hs : u⁻¹ < s) :
    modelCount ν a u s = segmentCost (nearPower ν a) (fun _ => 1) s u := by
  simp [modelCount,cutInt,intervalIntegral.integral_of_le (cutInterval hu hs).2.2.le,segmentCost]

lemma modelSum_eq (ν a : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hs : u⁻¹ < s) :
    modelSum ν a u s = segmentCost (nearPower ν a) (fun θ => log (s*θ)) s u := by
  have hi := near_int ν a hu hs
  have hp := (cutInterval hu hs).2.1
  have hj : IntegrableOn (fun θ => log θ * nearPower ν a θ) (Icc s⁻¹ u) := by
    suffices hh : ContinuousOn (fun θ => log θ * nearPower ν a θ) (uIcc s⁻¹ u) from
      (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hh.intervalIntegrable.1
    intro x hx
    have hx' := cutInt_domain hu hs hx
    exact ((continuousAt_id.log hx'.1.ne').mul (nearPower_cont ν a hx')).continuousWithinAt
  unfold modelSum modelCount cutInt segmentCost
  simp_rw [intervalIntegral.integral_of_le (cutInterval hu hs).2.2.le]
  rw [← integral_const_mul,← integral_add ((hi.mono_set Ioc_subset_Icc_self).const_mul _)
    (hj.mono_set Ioc_subset_Icc_self)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ hθ
  have ht := hp.trans hθ.1
  have hs' := zero_lt_one.trans (cutInterval hu hs).1
  dsimp only
  rw [Real.log_mul hs'.ne' ht.ne']
  ring

end P23081.V3

