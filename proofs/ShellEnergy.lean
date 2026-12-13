import ShellWeight
import Projection
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem shellEnergyPos {R : ℝ} (hr : 1 ≤ R) (q : ℝ) :
    0 < energy q (shell plateau R) := by
  have hi := energyIntCompact (shellSmooth plateauSmooth R).continuous (shellCompact plateauSupport R) q
  unfold energy
  apply (integral_pos_iff_support_of_nonneg _ hi).mpr
  · have h : 0 < volume (coreBand R) := ENNReal.toReal_pos_iff.mp (coreSize hr).1 |>.1
    apply lt_of_lt_of_le h
    apply measure_mono
    intro x hx
    change M x * speed x ^ q * shell plateau R x ^ 2 ≠ 0
    rw [coreOne hx]
    have := Mpos x
    have := speed_pos x
    positivity
  · intro x
    change 0 ≤ M x * speed x ^ q * shell plateau R x ^ 2
    have := Mpos x
    have := speed_pos x
    positivity

theorem shellMass {R : ℝ} (hr : 1 ≤ R) (k : ℝ) :
    (∫ x in ann R, M x * speed x ^ k) ≤
      (8 * (exp 1 * (2:ℝ)^|k|)) * energy k (shell plateau R) := by
  let A := ∫ x in ann R, M x * speed x ^ k
  let B := 8 * (exp 1 * (2:ℝ)^|k|)
  let f := fun y : R3 => M y * speed y ^ k * shell plateau R y ^ 2
  have hi : Integrable f := energyIntCompact (shellSmooth plateauSmooth R).continuous
    (shellCompact plateauSupport R) k
  have hf : 0 ≤ f := by
    intro x
    change 0 ≤ M x * speed x ^ k * shell plateau R x ^ 2
    have := Mpos x
    have := speed_pos x
    positivity
  have h : ∀ y ∈ coreBand R, A ≤ volume.real (coreBand R) * B * f y := by
    intro y hy
    have hp := Mpos y
    have hs := speed_pos y
    have ht : volume (ann R) ≠ ⊤ := by rw [annBand]; exact bandFinite _ _ _
    have hz := setIntegral_mono_on (weightInt k).integrableOn (integrableOn_const ht)
      (annMeas R) (fun x hx => annWeight hx (coreAnn hy) k)
    rw [setIntegral_const,smul_eq_mul] at hz
    refine hz.trans ((mul_le_mul_of_nonneg_right (coreSize hr).2 (by positivity)).trans_eq ?_)
    simp only [B,f,coreOne hy]
    ring
  have hc : volume (coreBand R) ≠ ⊤ := bandFinite _ _ _
  have hj := setIntegral_mono_on (integrableOn_const hc)
    (hi.const_mul (volume.real (coreBand R) * B)).integrableOn (bandMeas _ _ _) h
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,mul_assoc] at hj
  exact (le_of_mul_le_mul_left hj (coreSize hr).1).trans
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi (Eventually.of_forall hf))
      (by unfold B; positivity))
end P23081
