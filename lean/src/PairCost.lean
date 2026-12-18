import CollidePolar
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def deltaSq (F : Phase d → ℝ) (z : Phase d × Phase d) :=
  ENNReal.ofReal ((F z.2 - F z.1)^2)
def dirForm (B : Kernel) (F : Phase d → ℝ) := collisions B (deltaSq F)
def rootPair (f : Density d) (p : Phase d) := √(f p.1) * √(f p.2)
def fluctPair (f : Density d) (p : Phase d) := fluct f p.1 p.2
def changeLog (f : Density d) (z : Phase d × Phase d) :=
  jump (f z.1.1 * f z.1.2) (f z.2.1 * f z.2.2)

variable {B : Kernel} {F : Phase d → ℝ} {f : Vel d → ℝ}

@[fun_prop] theorem maxwell_cont : Continuous (maxwell (d:=d)) := by
  unfold maxwell; fun_prop

@[fun_prop] theorem deltaSq_meas (hF : Measurable F) : Measurable (deltaSq F) := by
  unfold deltaSq; fun_prop
@[fun_prop] theorem rootPair_meas (hf : Measurable f) : Measurable (rootPair f) := by
  unfold rootPair; fun_prop
@[fun_prop] theorem fluctPair_meas (hf : Measurable f) : Measurable (fluctPair f) := by
  unfold fluctPair fluct; fun_prop
@[fun_prop] theorem jump_meas : Measurable (uncurry jump) := by
  unfold uncurry jump
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const ?_
  exact Measurable.ite ((measurableSet_eq_fun measurable_fst measurable_const).union
    (measurableSet_eq_fun measurable_snd measurable_const)) measurable_const (by fun_prop)
@[fun_prop] theorem changeLog_meas (hf : Measurable f) : Measurable (changeLog f) :=
  jump_meas.comp (f:=fun z : Phase d × Phase d =>
    (f z.1.1 * f z.1.2, f z.2.1 * f z.2.2)) (by fun_prop)
@[fun_prop] theorem product_meas {b : ℝ → ℝ} (hb : Measurable b) (γ : ℝ) :
    Measurable (uncurry (product γ b)) := by
  unfold uncurry product
  exact Measurable.ite (measurable_snd measurableSet_Iic) (by fun_prop) measurable_const

theorem diss_eq (B : Kernel) (f : Density d) :
    diss B f = (4 : ℝ≥0∞)⁻¹ * collisions B (changeLog f) := rfl

theorem fluct_le (B : Kernel) (hf : ∀ v, 0 ≤ f v) :
    dirForm B (fluctPair f) ≤ diss B f := by
  refine le_trans ?_ (pair_bound B hf)
  refine lintegral_mono fun v => lintegral_mono fun w => lintegral_mono fun σ => ?_
  simp only [radius,angleAt,deltaSq,fluctPair,after]
  rw [sub_sq_comm]

theorem root_le (B : Kernel) (hf : ∀ v, 0 ≤ f v) :
    dirForm B (rootPair f) ≤ diss B f := by
  refine le_trans ?_ (sqrt_production B hf)
  refine lintegral_mono fun v => lintegral_mono fun w => lintegral_mono fun σ => ?_
  simp only [radius,angleAt,deltaSq,rootPair,after,sqDiff,Real.sqrt_mul (hf _)]
  rw [sub_sq_comm]

def rate (B : Kernel) (r θ : ℝ) := ENNReal.ofReal (B r θ)

theorem rate_meas (hB : Measurable (uncurry B)) (r : ℝ) : Measurable (rate B r) :=
  (hB.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal

theorem dirForm_polar [NeZero d] (hB : Measurable (uncurry B)) (hF : Measurable F) :
    dirForm B F =
    ∫⁻ v, ∫⁻ r, form (rate B r.val) (F ∘ state v r.val) ∂rays d := by
  rw [dirForm,collisions_polar hB (deltaSq_meas hF)]
  refine lintegral_congr fun v => lintegral_congr fun r => ?_
  rw [form_eq (rate_meas hB r.val) (hF.comp (state_cont_right v r.val).measurable)]
  rfl

end P23081.V3

