import PhiRise
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric

theorem core_positive [NeZero d] {W : ℝ → ℝ} (hw : Radial W) {t : ℝ} (ht : 1 < t) :
    ∃ c b : ℝ, 0 < c ∧ c < 1 ∧ 0 < b ∧ ∀ {f : Vel d → ℝ},
      (∀ x, c * cool t x ≤ f x) → ENNReal.ofReal b ≤ entropy W f := by
  obtain ⟨c,hc,hc',r,hr,hs⟩ := cool_dominates (d:=d) ht
  let S := closedBall (0:Vel d) r
  have hm : MeasurableSet S := measurableSet_closedBall
  let F := fun x : Vel d => ENNReal.ofReal
    (W ‖x‖ * maxwell x * phi ((c * cool t x) / maxwell x))
  have hF : Measurable F := by
    have := hw.meas
    unfold F phi; fun_prop
  have h₁ (x : Vel d) (hx : x ∈ S) : 1 < (c * cool t x)/maxwell x :=
    (one_lt_div (maxwell_pos _)).mpr (hs x (mem_closedBall_zero_iff.mp hx))
  have hp : 0 < ∫⁻ x in S, F x := by
    apply lt_of_not_ge; intro hn
    have he := (lintegral_eq_zero_iff hF).mp (nonpos_iff_eq_zero.mp hn)
    haveI : NeZero (volume.restrict S) := ⟨by
      intro hh
      have hz : volume S = 0 := by
        simpa using congrArg (fun m : Measure (Vel d) => m univ) hh
      exact (volBall_pos d hr).ne' hz⟩
    obtain ⟨x,hx,he⟩ := ((ae_restrict_mem hm).and he).exists
    exact (ENNReal.ofReal_pos.mpr
      (mul_pos (mul_pos (hw.positive _ (norm_nonneg _)) (maxwell_pos x)) (phi_strict (h₁ x hx)))).ne' he

  obtain ⟨b,_,hb,hb'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp
  refine ⟨c,b,hc,hc',ENNReal.ofReal_pos.mp hb,?_⟩
  intro f hf
  refine hb'.le.trans (le_trans (setLIntegral_mono' hm ?_) (setLIntegral_le_lintegral _ _))
  intro x hx
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (phi_rise (h₁ x hx).le
      (div_le_div_of_nonneg_right (hf x) (maxwell_pos x).le))
      (mul_pos (hw.positive _ (norm_nonneg _)) (maxwell_pos x)).le)

end P23081.V3

