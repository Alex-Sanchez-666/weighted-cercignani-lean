import VelocityAscoli
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}

open Topology Metric

def EnergyUnit (k : ℝ) (g : R3 → ℝ) : Prop :=
  Continuous g ∧ Integrable (fun x => M x * speed x^k * g x ^ 2) ∧ energy k g ≤ 1

theorem velocityMass (k : ℝ) {S : Set R3} (hs : IsCompact S) :
    ∃ B : ℝ, 0 < B ∧ ∀ g, EnergyUnit k g → (∫ z in S, |g z|) ≤ B := by
  let W := fun x => M x * speed x^k
  have hp (x : R3) : 0 < W x := mul_pos (Mpos x) (rpow_pos_of_pos (speed_pos x) _)
  have hc : Continuous W := (show Continuous M by unfold M gaussian; fun_prop).mul (speedPowerContinuous k)
  have hi : IntegrableOn (fun x => (W x)⁻¹) S :=
    ContinuousOn.integrableOn_compact hs (hc.inv₀ (fun x => (hp x).ne')).continuousOn
  have hn := integral_nonneg (μ := volume.restrict S) (fun x => (inv_pos.mpr (hp x)).le)
  refine ⟨1+(∫ x in S, (W x)⁻¹),by linarith,?_⟩
  intro f hf
  have ha : Integrable (fun x => W x * f x^2) := hf.2.1
  have hh : (∫ x in S, W x*f x^2) ≤ 1 :=
    (setIntegral_le_integral ha (Eventually.of_forall fun x => mul_nonneg (hp x).le
      (sq_nonneg _))).trans hf.2.2
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg (f x))
    (ha.integrableOn.add hi) ?_) ?_
  · filter_upwards with x
    change |f x| ≤ W x*f x^2 + (W x)⁻¹
    apply le_of_mul_le_mul_left _ (hp x)
    rw [mul_add,mul_inv_cancel₀ (hp x).ne']
    nlinarith [sq_nonneg (W x*|f x|-1),sq_nonneg (W x*f x),sq_abs (f x),
      show (W x*|f x|)^2 = (W x)^2*f x^2 by rw [mul_pow,sq_abs]]
  simp only [Pi.add_apply]
  rw [integral_add ha.integrableOn hi]
  exact add_le_add hh le_rfl
end P23081
