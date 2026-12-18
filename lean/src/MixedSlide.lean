import SmallSlide
import Tracks
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {u : ℕ → Vel d → ℝ} {v : Vel d → ℝ} {M : ℝ} {x y : ℕ → Vel d}

lemma tracks_mixed (hu : ∀ n, SqInt (u n)) (hb : ∀ n, mass2 (u n) ≤ M)
    (hv : SqInt v) (hc : Continuous v) (hx : Tendsto x atTop (𝓝 0)) :
    Tracks (fun n => pair2 (slide (x n) v) (u n)) (fun n => pair2 v (u n)) := by
  have ht := ((show Tendsto _ _ _ from small_slide hv hc hx).sqrt).mul_const (√M)
  rw [Real.sqrt_zero,zero_mul] at ht
  apply squeeze_zero_norm _ ht
  intro n
  rw [Real.norm_eq_abs,← pair2_sub (hv.slide _) hv (hu n)]
  exact (((hv.slide _).sub hv).cauchy (hu n)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb n)) (by positivity))

lemma tracks_fixed (hv : SqInt v) (hc : Continuous v) (hx : Tendsto x atTop (𝓝 0)) :
    Tracks (fun n => corr v (x n)) (fun _ => mass2 v) := by
  simpa only [corr,pair2_self] using
    tracks_mixed (u:=fun _ => v) (fun _ => hv) (fun _ => le_rfl) hv hc hx

lemma tracks_cross (hu : ∀ n, SqInt (u n)) (hb : ∀ n, mass2 (u n) ≤ M)
    (hv : SqInt v) (hc : Continuous v) (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) :
    Tracks (fun n => pair2 (slide (x n) (u n)) v * pair2 (slide (y n) v) (u n))
      (fun n => pair2 v (u n) ^ 2) := by
  have hn := hx.neg
  rw [neg_zero] at hn
  have hh : Tracks (fun n => pair2 (slide (x n) (u n)) v) (fun n => pair2 v (u n)) :=
    (tracks_mixed hu hb hv hc hn).congr (fun n => by rw [slide_adjoint,pair2_comm,neg_neg]) (fun _ => rfl)
  simp only [sq]
  have he (n : ℕ) (w : Vel d → ℝ) (hw : SqInt w) (hm : mass2 w = mass2 v) :
      |pair2 w (u n)| ≤ √(mass2 v)*√M := by
    refine (hw.cauchy (hu n)).trans ?_
    rw [hm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb n)) (by positivity)
  exact hh.mul (tracks_mixed hu hb hv hc hy) (fun n => he n _ (hv.slide _) (mass2_slide _ _))
    (fun n => he n _ hv rfl)

theorem SqInt.variation {u : Vel d → ℝ} (hu : SqInt u) (hv : SqInt v) :
    SqInt (V3.variation u v) := (hu.tensor hv).add (hv.tensor hu)

theorem mass2_variation {u : Vel d → ℝ} (hu : SqInt u) (hv : SqInt v) :
    mass2 (variation u v) ≤ 4 * mass2 u * mass2 v := by
  have h := mass2_add_le (hu.tensor hv) (hv.tensor hu)
  rw [mass2_tensor,mass2_tensor] at h
  exact h.trans_eq (by ring)

end P23081.V3

