import EntropyControl
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
def volBall (d : ℕ) (r : ℝ) := volume (closedBall (0 : Vel d) r)

lemma volBall_fin (d : ℕ) (r : ℝ) : volBall d r ≠ ⊤ := measure_closedBall_lt_top.ne
lemma volBall_center (v : Vel d) (r : ℝ) :
    volume (closedBall v r) = volBall d r := Measure.addHaar_closedBall_center _ _ _

lemma volBall_pos (d : ℕ) {r : ℝ} (hr : 0 < r) : 0 < volBall d r :=
  measure_closedBall_pos _ _ hr

lemma volBall_tiny [NeZero d] {K ε : ℝ≥0∞} (hk : K ≠ ⊤) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ volBall d r * K ≤ ε := by
  have hb : volume (ball (0 : Vel d) 1) < ⊤ := measure_ball_lt_top
  have ht : Tendsto (fun x : ℝ => ENNReal.ofReal (x^d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (NeZero.ne d),ENNReal.ofReal_zero] using
      ((show Continuous (fun x : ℝ => ENNReal.ofReal (x^d)) from ENNReal.continuous_ofReal.comp (continuous_id.pow d)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
  have hh := ENNReal.Tendsto.mul_const ht (b:=volume (ball (0:Vel d) 1) * K)
    (Or.inr (ENNReal.mul_ne_top hb.ne hk))
  rw [zero_mul] at hh
  obtain ⟨r,hr,hh'⟩ := (eventually_mem_nhdsWithin.and (ENNReal.tendsto_nhds_zero.mp hh _ he)).exists
  refine ⟨r,hr,?_⟩
  rw [volBall,Measure.addHaar_closedBall _ _ (le_of_lt (show 0 < r from hr)),mul_assoc]
  simpa only [Vel,finrank_euclideanSpace_fin] using hh'

theorem uniform_balls [NeZero d] {ε : ℝ≥0∞} (he : 0 < ε) (H₀ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {f : Vel d → ℝ}, Gas H₀ f → ∀ x : Vel d,
    (∫⁻ v in closedBall x r, dens f v) ≤ ε := by
  have he' := ENNReal.half_pos he.ne'
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (H₀/t)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds (x:=H₀)).div_atTop
        (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  obtain ⟨t,hT,ht'⟩ := ((eventually_gt_atTop 0).and (ENNReal.tendsto_nhds_zero.mp ht _ he')).exists
  obtain ⟨r,hr,hu⟩ := volBall_tiny (d:=d) (ENNReal.ofReal_ne_top (r:=exp (1+t))) he'
  refine ⟨r,hr,?_⟩
  intro f hf x
  refine (hf.uniform hT _).trans ?_
  rw [volBall_center]
  exact (add_le_add hu ht').trans (ENNReal.add_halves _).le

end P23081.V3

