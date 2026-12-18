import SmoothInjective
import SmoothMode
import SmoothQuad
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f g : Vel d → ℝ}

theorem MomentFree.vanish [NeZero d] (h : MomentFree f) (hd : 2 ≤ d)
    (ht : ∀ t, ∃ P : Vel d → ℝ, Continuous P ∧ PairInvariant P ∧
      ∀ x, smoothG t f x ≠ 0 → 0 < smoothG t f x * P x) : f =ᵐ[volume] 0 := by
  apply smooth_injective h.finite.int h.meas
  intro t
  obtain ⟨P,hp,hi,hn⟩ := ht t
  obtain ⟨a,b,c,rfl⟩ := hi.classify hd hp
  obtain ⟨hu,hz⟩ := h.smooth_test t a b c
  have hv : 0 ≤ (fun x => smoothG t f x * quad a b c x) := fun x => by
    by_cases he : smoothG t f x = 0
    · simp [he]
    exact (hn x he).le
  filter_upwards [(integral_eq_zero_iff_of_nonneg hv hu).mp hz] with x hx
  by_contra he
  exact (hn x he).ne' hx

lemma M_invariant (d : ℕ) : Invariant (tensor2 (maxwell (d:=d)) maxwell) :=
  fun Q => Eventually.of_forall (M_collide Q)

theorem linear_equilibrium (hd : 2 ≤ d) (h : MomentFree f)
    (hi : Invariant (variation f maxwell)) : f =ᵐ[volume] 0 := by
  letI : NeZero d := ⟨by omega⟩
  have hm : 0 ≤ (maxwell (d:=d)) := fun x => (maxwell_pos x).le
  apply h.vanish hd
  intro t
  have hp := smoothG_pos M_int hm (M_mass d) t
  refine ⟨_, (smoothG_cont h.finite.int t).div (smoothG_cont M_int t) (fun x => (hp x).ne'),
    hi.ratio_smooth (M_invariant d) h.finite.int M_int hm (M_mass d) t,?_⟩
  intro x hx
  rw [Pi.div_apply,← mul_div_assoc, ← sq]
  exact div_pos (sq_pos_of_ne_zero hx) (hp x)

lemma log_diff_strict {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x-y ≠ 0) :
    0 < (x-y)*(log x-log y) := by
  rcases (sub_ne_zero.mp hne).lt_or_gt with h|h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (Real.log_lt_log hx h))
  exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log hy h))

theorem nonlinear_equilibrium (hd : 2 ≤ d) (hf : Integrable f) (hn : 0 ≤ f)
    (ha : ∫ v, f v = 1) (h : MomentFree (f-maxwell)) (hi : Invariant (tensor2 f f)) :
    f =ᵐ[volume] maxwell := by
  letI : NeZero d := ⟨by omega⟩
  have hm : 0 ≤ (maxwell (d:=d)) := fun x => (maxwell_pos x).le
  suffices hz : f-maxwell =ᵐ[volume] 0 by
    filter_upwards [hz] with x hx using sub_eq_zero.mp hx
  apply h.vanish hd
  intro t
  have hp := smoothG_pos M_int hm (M_mass d) t
  have hp' := smoothG_pos hf hn ha t
  refine ⟨fun x => log (smoothG t f x) - log (smoothG t maxwell x),
    ((smoothG_cont hf t).log (fun x => (hp' x).ne')).sub
      ((smoothG_cont M_int t).log (fun x => (hp x).ne')),?_,?_⟩
  · intro c u v hv
    linarith only [hi.log_smooth hf hn ha t c u v hv,
      (M_invariant d).log_smooth M_int hm (M_mass d) t c u v hv]
  intro x
  rw [smoothG_sub hf M_int,Pi.sub_apply]
  exact log_diff_strict (hp' x) (hp x)

end P23081.V3

