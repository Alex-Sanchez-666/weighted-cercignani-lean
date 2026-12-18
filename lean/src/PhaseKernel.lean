import RadialBump
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
open scoped ContDiff
variable {e : ℝ} {p : Phase d}

scoped instance phaseHaar : Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
  inferInstanceAs (Measure.IsAddHaarMeasure
    ((volume : Measure (Vel d)).prod (volume : Measure (Vel d))))

def bumpMass (d : ℕ) (he : 0 < e) := ∫ p : Phase d, radialBump he p
def phaseKernel (he : 0 < e) (p : Phase d) := radialBump he p / bumpMass d he

lemma phaseBall_pos (he : 0 < e) (p : Phase d) : 0 < volume.real (closedBall p e) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume p he).ne'
    measure_closedBall_lt_top.ne

lemma bump_int (he : 0 < e) : Integrable (radialBump (d:=d) he) :=
  (bump_smooth he).continuous.integrable_of_hasCompactSupport (bump_compact he)

lemma bumpMass_lower (d : ℕ) (he : 0 < e) :
    volume.real (closedBall (0:Phase d) (e/2)) ≤ bumpMass d he := by
  let K := closedBall (0:Phase d) (e/2)
  have hi : IntegrableOn (fun _ : Phase d => (1:ℝ)) K :=
    integrableOn_const (measure_closedBall_lt_top.ne)
  have h : (∫ _ : Phase d in K, (1:ℝ)) ≤ ∫ p in K, radialBump he p :=
    setIntegral_mono_on hi (bump_int he).integrableOn measurableSet_closedBall
      (fun _ hp => (bump_inner he hp).ge)
  refine le_trans ?_ (h.trans (setIntegral_le_integral (bump_int he)
    (Eventually.of_forall (bump_nn he))))
  simp [K]

lemma bumpMass_pos (d : ℕ) (he : 0 < e) : 0 < bumpMass d he :=
  (phaseBall_pos (by positivity) _).trans_le (bumpMass_lower d he)

lemma kernel_smooth (d : ℕ) (he : 0 < e) : ContDiff ℝ ∞ (phaseKernel (d:=d) he) :=
  (bump_smooth he).div_const _

lemma kernel_pos (he : 0 < e) (p : Phase d) : 0 ≤ phaseKernel he p :=
  div_nonneg (bump_nn he p) (bumpMass_pos _ he).le

lemma kernel_outer (he : 0 < e) (hp : e ≤ ‖p‖) : phaseKernel he p = 0 := by
  rw [phaseKernel,bump_outer he hp,zero_div]

lemma kernel_mass (d : ℕ) (he : 0 < e) : (∫ p : Phase d, phaseKernel he p) = 1 := by
  unfold phaseKernel
  rw [integral_div]
  exact div_self (bumpMass_pos d he).ne'

lemma kernel_bound (he : 0 < e) (p x : Phase d) :
    |phaseKernel he x| ≤ (2:ℝ)^Module.finrank ℝ (Phase d) / volume.real (closedBall p e) := by
  have h : volume.real (closedBall p e) =
      (2:ℝ)^Module.finrank ℝ (Phase d) * volume.real (closedBall (0:Phase d) (e/2)) := by
    rw [Measure.addHaar_real_closedBall _ _ he.le,
      Measure.addHaar_real_closedBall _ _ (by positivity),← mul_assoc,← mul_pow,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [abs_of_nonneg (kernel_pos he x),phaseKernel,
    div_le_div_iff₀ (bumpMass_pos d he) (phaseBall_pos he p)]
  refine (mul_le_of_le_one_left (phaseBall_pos he p).le (bump_top he x)).trans ?_
  exact h.trans_le (mul_le_mul_of_nonneg_left (bumpMass_lower d he) (by positivity))

end P23081.V3

