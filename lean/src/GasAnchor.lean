import TinyBalls
import RootOverlap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric

lemma small_real {K ε : ℝ≥0∞} (hk : K ≠ ⊤) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ K * ENNReal.ofReal a ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := small_coefficient hk he
  obtain ⟨a,_,ha,ha'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  exact ⟨a,ENNReal.ofReal_pos.mp ha,(mul_le_mul_of_nonneg_left
    (ha'.le.trans le_self_add) (zero_le _)).trans h⟩

theorem gas_shift [NeZero d] (H₀ : ℝ) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ ∀ {f : Vel d → ℝ}, Gas H₀ f → GoodShift (root f) a r := by
  let A := ENNReal.ofReal (exp (1+4*H₀))
  have hA : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : 0 < ENNReal.ofReal (1/16) := by positivity
  obtain ⟨r,hr,hu⟩ := volBall_tiny (d:=d) hA he
  obtain ⟨a,ha,hv⟩ := small_real (ENNReal.mul_ne_top (volBall_fin d (2*bath d)) hA) he
  refine ⟨a,r,ha,hr,?_⟩
  intro f hf
  by_contra hn
  unfold GoodShift at hn
  push Not at hn
  let U := (closedBall (0:Vel d) r).indicator (fun _ => A)
  let V := (closedBall (0:Vel d) (2*bath d)).indicator (fun _ => A*ENNReal.ofReal a)

  have hh (y : Vel d) : overlap (basePart f H₀) y ≤ U y + V y := by
    by_cases hy : ‖y‖ ≤ 2*bath d
    swap
    · rw [overlap_far (lt_of_not_ge hy)]; exact zero_le _
    refine (overlap_bound hf y).trans ?_
    rcases le_total r ‖y‖ with hx|hx
    · apply le_add_left
      rw [show V y = A*ENNReal.ofReal a from indicator_of_mem (mem_closedBall_zero_iff.mpr hy) _]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hn y hx).le) (zero_le _)
    · apply le_add_right
      rw [show U y = A from indicator_of_mem (mem_closedBall_zero_iff.mpr hx) _]
      exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr ((le_abs_self _).trans
        ((hf.root_sq.corr_bound y).trans hf.root_mass.le)))
  have ht := (overlap_bottom hf).trans (lintegral_mono (μ:=volume) hh)
  change ENNReal.ofReal (1/4) ≤ ∫⁻ y, U y + V y at ht
  simp only [U,V] at ht
  rw [lintegral_add_left (measurable_const.indicator measurableSet_closedBall),
    lintegral_indicator measurableSet_closedBall,lintegral_indicator measurableSet_closedBall,
    setLIntegral_const,setLIntegral_const,mul_comm A,mul_comm (A*_),← mul_assoc _ A] at ht
  have hh' := ht.trans (add_le_add hu hv)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh'
  norm_num at hh'

theorem gas_translate {H₀ : ℝ} {f : ℕ → Vel d → ℝ}
    (hf : ∀ n, Gas H₀ (f n)) (h : SpinClose (fun n => rootPair (f n))) :
    TranslateSmall (fun n => root (f n)) := by
  haveI : NeZero d := ⟨by have := (hf 0).dim; omega⟩
  obtain ⟨a,r,ha,hr,hh⟩ := gas_shift (d:=d) H₀
  exact translate_products (hf 0).dim (fun n => (hf n).root_sq)
    (fun n => root_pos _) (fun n => (hf n).root_mass)
    ha hr (fun n => hh (hf n)) h

end P23081.V3

