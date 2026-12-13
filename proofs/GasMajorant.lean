import GasLower
open MeasureTheory Real Set Filter
namespace P23081
theorem shearProduct {u v : R3 → ℝ} (hu : Integrable u) (hv : Integrable v)
    (hm : Measurable u) (hn : Measurable v) (t : ℝ) :
    Integrable (fun z : GasState => u (z.1-t • z.2) * v z.2) ∧
    (∫ z : GasState, u (z.1-t • z.2) * v z.2) = (∫ x, u x)*(∫ y, v y) := by
  let F := fun z : GasState => u (z.1-t • z.2)*v z.2
  have hf : Measurable F := by unfold F; fun_prop
  have hi : Integrable F ((volume : Measure R3).prod (volume : Measure R3)) := by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun y => (hu.comp_sub_right (t • y)).mul_const (v y)
    have he (y : R3) : (∫ x, ‖F (x,y)‖) = (∫ x, ‖u x‖)*‖v y‖ := by
      simp only [F,norm_mul,integral_mul_const]
      rw [integral_sub_right_eq_self (fun x => ‖u x‖)]
    simp_rw [he]
    exact hv.norm.const_mul _
  refine ⟨hi, (integral_prod_symm F hi).trans ?_⟩
  simp only [F,integral_mul_const,integral_sub_right_eq_self,integral_const_mul]

noncomputable def wide (v : R3) := exp (-(1/8)*‖v‖^2)
noncomputable def gasMajor (t : ℝ) (z : GasState) :=
  speed z.2 ^ 2 * exp (-(1/8)*cloudY t z.1 z.2)
noncomputable def majorMass := (∫ x, wide x)*(∫ v, speed v ^ 2 * wide v)

theorem wideInt : Integrable wide := by
  unfold wide; simpa using gaussianMoment (by norm_num : (-3:ℝ)<0) (by norm_num : (0:ℝ)<1/8)

theorem wideSpeedInt : Integrable (fun v => speed v ^ 2 * wide v) := by
  have ha := gaussianMoment (by norm_num : (-3:ℝ)<1) (by norm_num : (0:ℝ)<1/8)
  have hb := gaussianMoment (by norm_num : (-3:ℝ)<2) (by norm_num : (0:ℝ)<1/8)
  have hc := wideInt.add ((ha.const_mul 2).add hb)
  refine hc.congr (Eventually.of_forall fun v => ?_)
  simp [wide,speed]
  ring

theorem gasMajorIntegral (t : ℝ) :
    Integrable (gasMajor t) ∧ (∫ z, gasMajor t z) = majorMass := by
  have he : gasMajor t = fun z : GasState => wide (z.1-t • z.2)*(speed z.2 ^ 2 * wide z.2) := by
    funext z
    unfold gasMajor wide cloudY
    rw [mul_add, exp_add]; ring
  rw [he]
  exact shearProduct wideInt wideSpeedInt (by unfold wide; fun_prop)
    (by unfold wide speed; fun_prop) t

theorem majorMassNonneg : 0 ≤ majorMass := by
  rw [← (gasMajorIntegral 0).2]
  exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) (exp_pos _).le

theorem majorEstimate {t C : ℝ} {u : GasState → ℝ} (hm : Measurable u)
    (hu : ∀ z, |u z| ≤ C*gasMajor t z) :
    Integrable u ∧ |∫ z, u z| ≤ C*majorMass := by
  have hi := (gasMajorIntegral t).1.const_mul C
  have he : ∀ᵐ z, ‖u z‖ ≤ C*gasMajor t z := Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hu z
  refine ⟨hi.mono' hm.aestronglyMeasurable he,?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hi he).trans_eq (by
    rw [integral_const_mul,(gasMajorIntegral t).2])
end P23081
