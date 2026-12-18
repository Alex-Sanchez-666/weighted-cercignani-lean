import ForcedEntropy
open MeasureTheory Real Set Filter Metric
open scoped NNReal ContDiff
namespace P23081
theorem strictNonradial (K : Kernel) {g : R3 → ℝ} {L : ℝ≥0} (hl : LipschitzWith L g)
    {R : ℝ} (hr : 0 < R) (hs : ∀ x : R3, R < ‖x‖ → g x = 0)
    (hne : g ≠ 0) :
    0 < quadraticForm K g := by
  have hn : (0 : Phase → ℝ) ≤ fun z => (inc g z)^2/4 := fun z =>
    div_nonneg (sq_nonneg _) (by norm_num)
  apply lt_of_le_of_ne (integral_nonneg hn)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg hn (formInt K hl)).mp he.symm
  have ha : ∀ᵐ z ∂base, ENNReal.ofReal (weight K z) ≠ 0 → (inc g z)^2/4 = 0 :=
    (ae_withDensity_iff (weight_meas K).ennreal_ofReal).mp hz
  unfold base angles at ha
  have hb := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha)
  obtain ⟨t,ht,hf,φ,hφ⟩ := activeAngle K hb
  apply hne
  have hg : Continuous (g) := hl.continuous
  apply (hg.ae_eq_iff_eq volume continuous_const).mp
  filter_upwards [Measure.ae_ae_of_ae_prod hφ] with x hx
  obtain ⟨y,hy,he'⟩ := largePartner hx (R+‖x‖+(R+‖x‖)/sin (t/2))
  obtain ⟨hxy,hy',hc,hd⟩ := escape x y ht φ hr hy
  have hw : 0 < weight K ((x,y),(t,φ)) := by
    have hm := Mpos x
    have hm' := Mpos y
    have hu := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    simp only [weight]
    positivity
  have heq := he' (ENNReal.ofReal_pos.mpr hw).ne'
  change (g (x+shift (x-y) t φ) + g (y-shift (x-y) t φ)
    -g x-g y)^2/4 = 0 at heq
  rw [hs _ hc,hs _ hd,hs _ hy'] at heq
  change g x = 0
  nlinarith

theorem strictSphereQ (K : Kernel) {g : R3 → ℝ} (hs : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hn : g ≠ 0) : 0 < sphereQ K g := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0:R3)
  rw [sphereQEq K hs.continuous.measurable]
  apply strictNonradial K hL (R := |R|+1) (by positivity) _ hn
  intro x hx
  by_contra he
  have hu := hR (subset_tsupport g he)
  rw [mem_closedBall,dist_zero_right] at hu
  linarith [le_abs_self R]
end P23081
