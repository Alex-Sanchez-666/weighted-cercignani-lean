import GasStep
open MeasureTheory Real Set Filter Topology
namespace P23081
noncomputable def gasIter (h : R3 → ℝ) (e T : ℝ) : ℕ → GasField
  | 0 => 0
  | n+1 => gasStep h e T (gasIter h e T n)

variable {T e : ℝ} {h : R3 → ℝ}
variable (ht : GasTime T) (hm : Measurable h) (he : ∀ v, |e*h v| ≤ 1/2)
include ht hm he

theorem gasIterControl (n : ℕ) : GasControl (gasIter h e T n) T gasRadius := by
  induction n with
  | zero =>
    rw [gasIter]
    refine ⟨gasRadiusPos.le,measurable_const,fun t _ x v => ?_⟩
    simpa only [Pi.zero_apply,abs_zero] using (mul_pos gasRadiusPos (exp_pos (-decay t*cloudY t x v))).le
  | succ n ih => exact gasStepControl ht hm he ih

theorem gasIterBound (n : ℕ) :
    GasBound (gasIter h e T n - gasIter h e T (n+1)) T (gasRadius*(1/2)^n) := by
  induction n with
  | zero =>
    intro t hu x v
    simpa only [gasIter,Pi.sub_apply,Pi.zero_apply,zero_sub,abs_neg,pow_zero,mul_one] using
      (gasIterControl ht hm he 1).bound t hu x v
  | succ n ih =>
    rw [pow_succ,← mul_assoc,mul_one_div]
    exact gasStepDiff ht (gasIterControl ht hm he n) (gasIterControl ht hm he (n+1))
      (mul_nonneg gasRadiusPos.le (by positivity)) ih

theorem gasGeom (t : ℝ) (x v : R3) (n : ℕ) :
    dist (gasIter h e T n t x v) (gasIter h e T (n+1) t x v) ≤
      gasRadius*envelopeY t x v*(1/2)^n := by
  by_cases hu : t ∈ Icc 0 T
  · rw [Real.dist_eq,mul_right_comm]
    exact gasIterBound ht hm he n t hu x v
  have hz (k : ℕ) : gasIter h e T k t x v = 0 := by
    cases k <;> simp [gasIter,gasStep,hu]
  rw [hz,hz,dist_self]
  exact mul_nonneg (mul_nonneg gasRadiusPos.le (exp_pos _).le) (by positivity)

theorem gasFixed : ∃ f : GasField, GasControl f T gasRadius ∧
    ∀ t ∈ Icc 0 T, ∀ x v, f t x v = gasStep h e T f t x v := by
  have hc (t : ℝ) (x v : R3) := cauchySeq_of_le_geometric (1/2)
    (gasRadius*envelopeY t x v) (f := fun n => gasIter h e T n t x v)
    (by norm_num) (gasGeom ht hm he t x v)
  choose f hf using fun t x v => cauchySeq_tendsto_of_complete (hc t x v)
  have hb : GasControl f T gasRadius := by
    refine ⟨gasRadiusPos.le,?_,fun t hu x v => ?_⟩
    · exact measurable_of_tendsto_metrizable
        (f := fun n (z : GasPoint) => gasIter h e T n z.1 z.2.1 z.2.2)
        (fun n => (gasIterControl ht hm he n).meas)
        (tendsto_pi_nhds.mpr fun z => hf z.1 z.2.1 z.2.2)
    exact le_of_tendsto (hf t x v).abs (Eventually.of_forall fun n =>
      (gasIterControl ht hm he n).bound t hu x v)
  have herr (n : ℕ) : GasBound (gasIter h e T n - f) T (2*gasRadius*(1/2)^n) := by
    intro t _ x v
    have ha := dist_le_of_le_geometric_of_tendsto (1/2) (gasRadius*envelopeY t x v)
      (f := fun k => gasIter h e T k t x v) (by norm_num) (gasGeom ht hm he t x v) (hf t x v) n
    rw [Real.dist_eq] at ha
    exact ha.trans_eq (by ring)
  refine ⟨f,hb,fun t hu x v => ?_⟩
  have hs := (hf t x v).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique hs ?_
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hp : Tendsto (fun n : ℕ => 2*gasRadius*(1/2)^n/2*envelopeY t x v) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num)).const_mul (2*gasRadius)).div_const 2).mul_const (envelopeY t x v)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    (fun n => dist_nonneg) (fun n => ?_)
  rw [Real.dist_eq]
  have := gasRadiusPos
  exact gasStepDiff (h := h) (e := e) ht (gasIterControl ht hm he n) hb
    (by positivity) (herr n) t hu x v
end P23081
