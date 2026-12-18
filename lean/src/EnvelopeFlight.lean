import FlatPacket
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure LogEnvelope (f : Vel d → ℝ) (R η J : ℝ) : Prop where
  pos : ∀ x, 0 < f x
  coef : 0 < J
  upper : ∀ x, log (f x) ≤ J
  lower : ∀ x, -log (f x) ≤ J * (R+‖x‖)^η

variable {p p' u : Phase d} {r θ R η J : ℝ} {f : Vel d → ℝ}

lemma Flight.outside (h : Flight p p' r θ) (hr : 1 ≤ r)
    (h₁ : ‖u.1‖ ≤ R) (h₂ : ‖u.2‖ ≤ R) (hu : R ≤ radius u) :
    R+‖p'.1‖ ≤ 8*spread u p*r ∧ R+‖p'.2‖ ≤ 8*spread u p*r := by
  have hs := spread_one u p
  have ht := radius_back p u
  rw [h.rad] at ht
  have he : r*θ ≤ 2*r := by nlinarith [h.ang.2,pi_le_four]
  have hb (x y : Vel d) (hx : ‖x-y‖ ≤ r*θ) : ‖y‖ ≤ 2*r + ‖x‖ := by
    have hw := norm_le_norm_sub_add y x
    rw [norm_sub_rev] at hw; linarith
  constructor
  · have hx : ‖p.1-u.1‖ ≤ spread u p := by unfold spread; linarith [norm_nonneg (p.2-u.2)]
    nlinarith [hb _ _ h.left,norm_le_norm_sub_add p.1 u.1]
  · have hx : ‖p.2-u.2‖ ≤ spread u p := by unfold spread; linarith [norm_nonneg (p.1-u.1)]
    nlinarith [hb _ _ h.right,norm_le_norm_sub_add p.2 u.2]

lemma LogEnvelope.pair_bound (h : LogEnvelope f R η J) (he : 0 < η) (he' : η ≤ 2)
    (hf : Flight p p' r θ) (hr : 1 ≤ r)
    (h₁ : ‖u.1‖ ≤ R) (h₂ : ‖u.2‖ ≤ R) (hu : R ≤ radius u) :
    log (tensor2 f f p / tensor2 f f p') ≤ 130*J*spread u p^2*r^η := by
  have hb := hf.outside hr h₁ h₂ hu
  have hs := spread_one u p
  have hR := (norm_nonneg _).trans h₁
  have hl (x : Vel d) (hx : R + ‖x‖ ≤ 8*spread u p*r) :
      -log (f x) ≤ J*((8*spread u p)^2 * r^η) := by
    apply (h.lower x).trans
    apply mul_le_mul_of_nonneg_left _ h.coef.le
    have hp : 1 ≤ 8*spread u p := by linarith
    refine (Real.rpow_le_rpow (by positivity) hx he.le).trans ?_
    rw [Real.mul_rpow (by linarith : 0 ≤ 8*spread u p) hf.pos.le]
    have hi := Real.rpow_le_rpow_of_exponent_le hp he'
    rw [Real.rpow_two] at hi
    exact mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hf.pos.le _)
  have hd := le_mul_of_one_le_right h.coef.le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs (n:=2)) (Real.one_le_rpow hr he.le))
  rw [pair_log h.pos h.pos,log_div (h.pos _).ne' (h.pos _).ne',log_div (h.pos _).ne' (h.pos _).ne']
  linarith only [h.upper p.1,h.upper p.2,hl _ hb.1,hl _ hb.2,hd]

end P23081.V3

