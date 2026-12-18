import VariationLimit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def bell (x : Vel d) := √(√(maxwell x))
def anchorM (x : Vel d) := bell x * √(maxwell x)
def localRoot (f : Vel d → ℝ) (x : Vel d) := bell x * deviation f x
def baseH (f : Vel d → ℝ) := sqCost (localRoot f)

@[fun_prop] lemma bell_cont : Continuous (bell (d:=d)) := by unfold bell; fun_prop
@[fun_prop] lemma anchorM_cont : Continuous (anchorM (d:=d)) := by unfold anchorM; fun_prop
@[fun_prop] lemma localRoot_meas {f : Vel d → ℝ} (h : Measurable f) :
    Measurable (localRoot f) := bell_cont.measurable.mul (deviation_meas h)

lemma bell_pos (x : Vel d) : 0 < bell x := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (maxwell_pos x))
lemma bell_sq (x : Vel d) : bell x^2 = √(maxwell x) := Real.sq_sqrt (Real.sqrt_nonneg _)
lemma bell_one (x : Vel d) : bell x ≤ 1 :=
  (Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr (maxwell_one x)))

lemma anchorM_bound (x : Vel d) : anchorM x^2 ≤ maxwell x := by
  rw [anchorM,mul_pow,sq_sqrt (maxwell_pos x).le]
  exact mul_le_of_le_one_left (maxwell_pos x).le (pow_le_one₀ (bell_pos _).le (bell_one _))

lemma anchorM_sq [NeZero d] : SqInt (anchorM (d:=d)) :=
  ⟨anchorM_cont.measurable,M_int.mono' (anchorM_cont.pow _).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (anchorM x))]
      exact anchorM_bound x)⟩

lemma anchorM_mass [NeZero d] : 0 < mass2 (anchorM (d:=d)) := by
  apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (anchorM x)) anchorM_sq.int).mpr
  have hp (x : Vel d) : 0 < anchorM x := mul_pos (bell_pos x) (Real.sqrt_pos.mpr (maxwell_pos x))
  rw [show support (fun x : Vel d => anchorM x^2) = univ by
    ext x; simp [mem_support,(hp x).ne']]
  exact isOpen_univ.measure_pos volume univ_nonempty

lemma baseH_le (f : Vel d → ℝ) : baseH f ≤ ∫⁻ x, devSq f x := by
  apply lintegral_mono; intro x
  apply ENNReal.ofReal_le_ofReal
  rw [localRoot,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (bell_pos x).le (bell_one x))

lemma Gas.local_sq {f : Vel d → ℝ} {H₀ : ℝ} (h : Gas H₀ f) : SqInt (localRoot f) :=
  SqInt.of_cost (localRoot_meas h.meas)
    (ne_top_of_le_ne_top (by finiteness : (2 : ℝ≥0∞) ≠ ⊤) ((baseH_le _).trans h.deviation_bound))

lemma local_control (d : ℕ) (R : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Vel d → ℝ,
    (∫⁻ v, coreFn R (devSq f) v) ≤ C * baseH f := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Vel d) R).exists_bound_of_continuousOn
    ((bell_cont.inv₀ (fun x => (bell_pos x).ne')).pow 2).continuousOn
  refine ⟨ENNReal.ofReal (max C 0),ENNReal.ofReal_ne_top,fun f => ?_⟩
  rw [baseH,sqCost,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro x
  by_cases h : ‖x‖ ≤ R
  · have hc := hC x (by simpa using h)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hc
    dsimp only
    rw [coreFn,indicator_of_mem (show x ∈ {x | ‖x‖ ≤ R} from h),devSq,
      ← ENNReal.ofReal_mul (le_max_right _ _),localRoot,mul_pow,← mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply le_mul_of_one_le_left (sq_nonneg _)
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc.trans (le_max_left _ _)) (sq_nonneg _))
    rw [← mul_pow, inv_mul_cancel₀ (bell_pos x).ne',one_pow]
  simp [coreFn,h]

end P23081.V3

