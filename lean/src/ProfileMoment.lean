import SplitStability
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma poly_meas (k : ℕ) : Measurable (polyField (d:=d) k) := by unfold polyField; fun_prop

lemma poly_mm [NeZero d] (k : ℕ) :
    (∫⁻ x : Vel d, polyField k x * mm x) ≠ ⊤ := by
  have hi : Integrable (fun x : Vel d => (max 1 ‖x‖)^k * maxwell x) := by
    apply (M_int.add (M_power k)).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (maxwell_pos _).le)]
    rcases le_total ‖x‖ 1 with h|h
    · rw [max_eq_left h,one_pow,one_mul,Pi.add_apply]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (maxwell_pos _).le)
    rw [max_eq_right h,Pi.add_apply]
    exact le_add_of_nonneg_left (maxwell_pos _).le
  have h := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => mul_nonneg (by positivity) (maxwell_pos x).le)
  simp only [fun x : Vel d => ENNReal.ofReal_mul (by positivity : 0 ≤ (max 1 ‖x‖)^k) (q:=maxwell x)] at h
  unfold polyField mm
  rw [← h]
  finiteness

lemma poly_exp {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Vel d → ℝ,
    (∫⁻ x, polyField k x * dens f x) ≤ C * moment a η f := by
  obtain ⟨C,hC,hc⟩ := exponential_power ha hη k
  refine ⟨ENNReal.ofReal (max 1 C),ENNReal.ofReal_ne_top,fun f => ?_⟩
  rw [moment,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro x
  dsimp only [polyField,dens]
  rw [ENNReal.ofReal_mul (exp_pos _).le,← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ max 1 C)]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  apply ENNReal.ofReal_le_ofReal
  rcases le_total ‖x‖ 1 with h|h
  · rw [max_eq_left h,one_pow]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp_iff.mpr (by positivity))
  rw [max_eq_right h]
  exact (hc _ h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

lemma exp_partition [NeZero d] {a η H₀ B' : ℝ} {X : Regime d} (ha : 0 < a) (hη : 0 < η)
    (hx : ∀ {B f}, X B f → expGas H₀ a η B' f) : MomentSplit X := by
  intro k
  obtain ⟨C,hC,hc⟩ := poly_exp (d:=d) ha hη k
  refine ⟨C*ENNReal.ofReal B'+(∫⁻ x : Vel d, polyField k x * mm x),
    ENNReal.add_ne_top.mpr ⟨by finiteness,poly_mm _⟩,fun {B f} h => ?_⟩
  have hf := hx h
  refine ⟨∅,MeasurableSet.empty,by simp,?_⟩
  rw [compl_empty,setLIntegral_univ]
  have hi := (poly_meas k).mul (dens_meas hf.1.meas)
  refine le_trans ?_ (add_le_add ((hc f).trans (mul_le_mul_of_nonneg_left hf.2 (zero_le _))) le_rfl)
  rw [← lintegral_add_left hi]
  apply lintegral_mono; intro x
  dsimp only
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (devSq_le hf.1.pos x) (zero_le _)

end P23081.V3

