import Conditioning
open MeasureTheory Real Set Filter Metric
namespace P23081

theorem overlapPos {d : ℝ} (hd : 0 < d) : 0 < sample maxwellLaw 2 (allowed d 2)ᶜ := by
  let U := ball (0:R3) (d/2)
  have hu : 0 < maxwellLaw U := by
    have hm : Measurable M := by unfold M gaussian; fun_prop
    have ha : (volume : Measure R3) ≪ maxwellLaw :=
      withDensity_absolutelyContinuous' hm.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (Mpos x)).ne')
    exact pos_of_ne_zero (fun h => (measure_ball_pos volume (0:R3) (half_pos hd)).ne' (ha h))
  have hs : univ.pi (fun _ : Fin 2 => U) ⊆ (allowed d 2)ᶜ := by
    intro x hx hx'
    have h₁ := hx (0:Fin 2) (mem_univ _)
    have h₂ := hx (1:Fin 2) (mem_univ _)
    have h₃ := hx' 0 1 (by decide)
    change x 0 ∈ ball (0:R3) (d/2) at h₁
    change x 1 ∈ ball (0:R3) (d/2) at h₂
    rw [mem_ball,dist_zero_right] at h₁ h₂
    linarith [norm_sub_le (x 0) (x 1)]
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [sample,Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin]
  exact pos_of_ne_zero (pow_ne_zero _ hu.ne')

theorem acceptStrict {a d : ℝ} (ha : 0 < a) (hd : 0 < d) : accept a d < 1 := by
  have ht := ((acceptBounds ha.le d).2.trans_lt ENNReal.one_lt_top).ne
  unfold accept at ht ⊢
  rw [← freeNormalized ha.le]
  apply ENNReal.tsum_lt_tsum (i := 2) ht (fun n => measure_mono (subset_univ _))
  have hp : poissonWeight a 2 ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [freeCenters,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.mul_lt_mul_left hp ENNReal.ofReal_ne_top,measure_univ]
  have h := overlapPos hd
  rw [prob_compl_eq_one_sub (allowedMeas d 2)] at h
  exact tsub_pos_iff_lt.mp h
end P23081
