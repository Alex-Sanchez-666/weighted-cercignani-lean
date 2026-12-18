import GainReturn
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {E : Type*} [MeasureSpace E]

structure SqInt (u : E → ℝ) : Prop where
  meas : Measurable u
  int : Integrable (fun v => (u v)^2)

def mass2 (u : E → ℝ) : ℝ := ∫ v, (u v)^2
def pair2 (u v : E → ℝ) : ℝ := ∫ x, u x * v x
def sqCost (u : E → ℝ) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal ((u v)^2)

variable {u v w : E → ℝ}

theorem mass2_nn (u : E → ℝ) : 0 ≤ mass2 u := integral_nonneg fun _ => sq_nonneg _

theorem SqInt.mem (h : SqInt u) : MemLp u 2 :=
  (memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).mpr h.int

theorem SqInt.of_mem (h : Measurable u) (hi : MemLp u 2) : SqInt u :=
  ⟨h,(memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp hi⟩

theorem SqInt.add (hu : SqInt u) (hv : SqInt v) : SqInt (u+v) :=
  SqInt.of_mem (hu.meas.add hv.meas) (hu.mem.add hv.mem)

theorem SqInt.sub (hu : SqInt u) (hv : SqInt v) : SqInt (u-v) :=
  SqInt.of_mem (hu.meas.sub hv.meas) (hu.mem.sub hv.mem)

theorem SqInt.scale (hu : SqInt u) (c : ℝ) : SqInt (fun x => c*u x) :=
  SqInt.of_mem (measurable_const.mul hu.meas) (hu.mem.const_mul _)

theorem SqInt.prod_int (hu : SqInt u) (hv : SqInt v) : Integrable (fun x => u x * v x) :=
  hu.mem.integrable_mul hv.mem

theorem SqInt.pull {F : Type*} [MeasureSpace F] (hu : SqInt u) {p : F → E}
    (hp : MeasurePreserving p) : SqInt (u ∘ p) :=
  ⟨hu.meas.comp hp.measurable,hp.integrable_comp_of_integrable hu.int⟩

theorem SqInt.cost (hu : SqInt u) : sqCost u = ENNReal.ofReal (mass2 u) :=
  (ofReal_integral_eq_lintegral_ofReal hu.int (Eventually.of_forall fun _ => sq_nonneg _)).symm

lemma SqInt.of_cost (h : Measurable u) (hc : sqCost u ≠ ⊤) : SqInt u := by
  constructor
  · exact h
  refine ⟨(h.pow_const 2).aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  simp only [Real.enorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
  exact lt_of_le_of_ne le_top hc

abbrev Hilbert (E : Type*) [MeasureSpace E] := Lp ℝ 2 (volume : Measure E)
noncomputable def SqInt.vec (h : SqInt u) : Hilbert E := h.mem.toLp u

theorem SqInt.inner (hu : SqInt u) (hv : SqInt v) : ⟪hu.vec,hv.vec⟫ = pair2 u v := by
  rw [L2.inner_def,pair2]
  apply integral_congr_ae
  filter_upwards [hu.mem.coeFn_toLp,hv.mem.coeFn_toLp] with x hx hy
  simp [vec,hx,hy,RCLike.inner_apply,mul_comm]

theorem SqInt.norm_sq (hu : SqInt u) : ‖hu.vec‖^2 = mass2 u := by
  rw [← real_inner_self_eq_norm_sq,hu.inner hu,pair2,mass2]
  simp only [sq]

theorem SqInt.norm (hu : SqInt u) : ‖hu.vec‖ = √(mass2 u) := by
  rw [← hu.norm_sq,sqrt_sq (norm_nonneg _)]

theorem SqInt.dist_sq (hu : SqInt u) (hv : SqInt v) :
    dist hu.vec hv.vec ^ 2 = mass2 (u-v) := by
  rw [dist_eq_norm, ← (hu.sub hv).norm_sq]
  rfl

theorem SqInt.cauchy (hu : SqInt u) (hv : SqInt v) :
    |pair2 u v| ≤ √(mass2 u)*√(mass2 v) := by
  rw [← hu.inner hv,← hu.norm,← hv.norm]
  exact abs_real_inner_le_norm _ _

end P23081.V3

