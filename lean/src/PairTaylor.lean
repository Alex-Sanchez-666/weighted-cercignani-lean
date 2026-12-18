import GasRegion
open MeasureTheory Real Set Filter
namespace P23081

theorem envelopeOne {t : ℝ} (ht : t ≤ 1/16) (x v : R3) : envelopeY t x v ≤ 1 := by
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [decayLower ht]) (cloudYNonneg _ _ _)

noncomputable def pairError (A B T e : ℝ) := 2*gasRadius*B*√T+A^2*e

variable {T e A B t : ℝ} {h : R3 → ℝ} {f : GasField}
theorem CloudWindow.pointBound (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x v : R3) : f t x v ≤ gasRadius :=
  (le_abs_self _).trans ((hw.mild.control.bound t ht x v).trans
    (mul_le_of_le_one_right gasRadiusPos.le (envelopeOne (ht.2.trans hw.time.small) x v)))

theorem CloudWindow.pairTaylor (hw : CloudWindow h T e A B f) (he : 0 < e)
    (ha : 0 < A) (hb : 0 < B) (ht : t ∈ Icc 0 T) (x v w : R3) :
    |(f t x v*f t x w-freeCloud t x v*freeCloud t x w)/e -
      freeCloud t x v*freeCloud t x w*(h v+h w)| ≤ pairError A B T e := by
  let F := freeCloud t x
  let g := fun y => f t x y-F y
  let r := fun y => g y/e-F y*h y
  have hu (y : R3) := envelopeOne (ht.2.trans hw.time.small) x y
  have h1 (y : R3) : |F y| ≤ gasRadius := (freeControl.bound t ht x y).trans
    (mul_le_of_le_one_right gasRadiusPos.le (hu y))
  have h2 (y : R3) : |g y| ≤ A*e := (hw.close t ht x y).trans
    (mul_le_of_le_one_right (by positivity) (hu y))
  have h3 (y : R3) : |r y| ≤ B*√T := (hw.firstOrder t ht x y).trans
    (mul_le_of_le_one_right (by positivity) (hu y))
  have h4 (y z : R3) : |F y*r z| ≤ gasRadius*(B*√T) := by
    rw [abs_mul]
    exact mul_le_mul (h1 y) (h3 z) (abs_nonneg _) gasRadiusPos.le
  have h5 : |g v*g w/e| ≤ A^2*e := by
    rw [abs_div,abs_of_pos he,abs_mul]
    apply (div_le_iff₀ he).mpr
    exact (mul_le_mul (h2 v) (h2 w) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have heq : (f t x v*f t x w-F v*F w)/e - F v*F w*(h v+h w) =
      F w*r v + F v*r w + g v*g w/e := by
    unfold r g
    ring
  change |(f t x v*f t x w-F v*F w)/e - F v*F w*(h v+h w)| ≤ _
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (h4 w v) (h4 v w))) h5).trans_eq (by unfold pairError; ring))

theorem CloudWindow.jumpTaylor (hw : CloudWindow h T e A B f) (he : 0 < e)
    (ha : 0 < A) (hb : 0 < B) (ht : t ∈ Icc 0 T) (x : R3) (z : Phase) :
    |(f t x (z.1.1+jump z)*f t x (z.1.2-jump z)-f t x z.1.1*f t x z.1.2)/e -
      freeCloud t x z.1.1*freeCloud t x z.1.2*inc h z| ≤ 2*pairError A B T e := by
  have hu := hw.pairTaylor he ha hb ht x (z.1.1+jump z) (z.1.2-jump z)
  rw [cloudBalance t x z.1.1 z.1.2 (jump z) (elastic_energy _ _ _ _)] at hu
  have hv := hw.pairTaylor he ha hb ht x z.1.1 z.1.2
  have hx := (abs_sub _ _).trans (add_le_add hu hv)
  rw [two_mul]
  refine le_trans (le_of_eq ?_) hx
  congr 1
  unfold inc
  ring
end P23081
