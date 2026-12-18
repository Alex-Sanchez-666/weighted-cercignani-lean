import BeltLimit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
open scoped ContDiff
variable {e : ℝ} {p : Phase d}

def phaseSq (p : Phase d) := ‖p.1‖^2+‖p.2‖^2

lemma phaseSq_nonneg (p : Phase d) : 0 ≤ phaseSq p := by unfold phaseSq; positivity

lemma phaseSq_lower (p : Phase d) : ‖p‖^2 ≤ phaseSq p := by
  rw [Prod.norm_def,phaseSq]
  rcases le_total ‖p.1‖ ‖p.2‖ with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

lemma phaseSq_upper (p : Phase d) : phaseSq p ≤ 2 * ‖p‖^2 := by
  rw [phaseSq,two_mul,Prod.norm_def]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)

lemma phaseSq_smooth : ContDiff ℝ ∞ (phaseSq (d:=d)) :=
  (ContDiff.norm_sq ℝ contDiff_fst).add (ContDiff.norm_sq ℝ contDiff_snd)

def cutoffSq (he : 0 < e) : ContDiffBump (0:ℝ) :=
  ⟨e^2/2,e^2,by positivity,by nlinarith⟩

def radialBump (he : 0 < e) (p : Phase d) := cutoffSq he (phaseSq p)

lemma bump_smooth (he : 0 < e) : ContDiff ℝ ∞ (radialBump (d:=d) he) :=
  (cutoffSq he).contDiff.comp phaseSq_smooth

lemma bump_nn (he : 0 < e) (p : Phase d) : 0 ≤ radialBump he p := (cutoffSq he).nonneg

lemma bump_top (he : 0 < e) (p : Phase d) : radialBump he p ≤ 1 := (cutoffSq he).le_one

lemma bump_inner (he : 0 < e) (hp : p ∈ closedBall 0 (e/2)) : radialBump he p = 1 := by
  apply (cutoffSq he).one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right] at hp ⊢
  rw [Real.norm_eq_abs,abs_of_nonneg (phaseSq_nonneg p)]
  change phaseSq p ≤ e^2/2
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hp 2,phaseSq_upper p]

lemma bump_outer (he : 0 < e) (hp : e ≤ ‖p‖) : radialBump he p = 0 := by
  apply (cutoffSq he).zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (phaseSq_nonneg p)]
  exact (pow_le_pow_left₀ he.le hp 2).trans (phaseSq_lower p)

lemma bump_compact (he : 0 < e) : HasCompactSupport (radialBump (d:=d) he) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:Phase d) e) fun p hp => ?_
  rw [mem_closedBall,dist_zero_right,not_le] at hp
  exact bump_outer he hp.le

end P23081.V3

