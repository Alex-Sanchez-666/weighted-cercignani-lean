import ImpactOperator
import GasIntegral
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : GasField} {T t A : ℝ}

def SliceCont (g : GasField) (T : ℝ) :=
  ∀ t ∈ Icc 0 T, Continuous (fun z : R3 × R3 => g t z.1 z.2)

lemma flight_small (ht : t ≤ 1/16) (x v : R3) : envelopeY t x v ≤ 1 :=
  (partnerDecay ht x v).trans (exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖]))

lemma impact_continuous (hc : GasControl g T A) (ht : t ∈ Icc 0 T)
    (hT : T ≤ 1/16) (h : SliceCont g T) (w : R3) :
    Continuous fun z : R3 × R3 => ∫ a, gasTerm (g t z.1) (g t z.1) z.2 w a ∂angles := by
  have hm (x : R3) : Measurable (g t x) :=
    hc.meas.eval measurable_const measurable_const measurable_id
  simp_rw [← (impactTermEq (hm _) _ _).2]
  rw [continuous_iff_continuousAt]
  intro z
  let F := fun z : R3 × R3 => impactTerm (g t z.1) z.2 w
  let R := ‖z.2-w‖ + 1
  apply continuousAt_of_dominated (F := F) (bound := fun _ => R * (A*A + A*A))
  · exact Eventually.of_forall fun y =>
      ((impactTermEq (hm y.1) _ _).1.mpr (gasAngleInt hc hc hT ht y.1 y.2 w)).aestronglyMeasurable
  · have hv : ∀ᶠ y : R3 × R3 in 𝓝 z, ‖y.2-w‖ < R :=
      ((continuous_snd.sub (continuous_const (y := w))).norm.tendsto z).eventually
        (gt_mem_nhds (by unfold R; linarith))
    filter_upwards [hv] with y hy
    filter_upwards [surfaceUnit] with n hn
    have hA := hc.pos
    have hu (v) : |g t y.1 v| ≤ A :=
      (hc.bound t ht y.1 v).trans (mul_le_of_le_one_right hA (flight_small (ht.2.trans hT) _ _))
    have hs : max (inner ℝ (y.2-w) n) 0 ≤ R := by
      have hi := real_inner_le_norm (y.2-w) n
      rw [hn,mul_one] at hi
      exact max_le (hi.trans hy.le) ((norm_nonneg _).trans hy.le)
    have hb (v u) : |g t y.1 v*g t y.1 u| ≤ A*A := by
      rw [abs_mul]
      exact mul_le_mul (hu _) (hu _) (abs_nonneg _) hA
    unfold F impactTerm
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (le_max_right _ (0:ℝ))]
    exact mul_le_mul hs ((abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _)))
      (abs_nonneg _) ((norm_nonneg _).trans hy.le)
  · exact integrable_const _
  · filter_upwards with n
    let u := fun z : R3 × R3 => g t z.1 z.2
    have hu : Continuous u := h t ht
    change ContinuousAt (fun z : R3 × R3 => impactTerm (fun v => u (z.1,v)) z.2 w n) z
    unfold impactTerm kick
    fun_prop

end P23081.V3

