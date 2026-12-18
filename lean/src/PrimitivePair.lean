import ZeroBranch
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {t r : ℝ} {a b u v : ℝ → ℝ}

structure TimePrimitive (t : ℝ) (a u : ℝ → ℝ) : Prop where
  int : IntegrableOn u (Ioc 0 t)
  eqn : ∀ r ∈ Icc 0 t, a r = a 0 + ∫ z in Ioc 0 r, u z

theorem TimePrimitive.cut (ha : TimePrimitive t a u) (hr : r ∈ Icc 0 t) :
    TimePrimitive r a u :=
  ⟨ha.int.mono_set (Ioc_subset_Ioc_right hr.2),fun z hz => ha.eqn z ⟨hz.1,hz.2.trans hr.2⟩⟩

theorem TimePrimitive.tail (ha : TimePrimitive t a u) (hr : r ∈ Icc 0 t) :
    (∫ z in Ioc r t, u z) = a t - a r := by
  have ht := hr.1.trans hr.2
  have hh := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr (ha.cut hr).int)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2).mpr
      (ha.int.mono_set (Ioc_subset_Ioc_left hr.1)))
  rw [intervalIntegral.integral_of_le hr.1,intervalIntegral.integral_of_le hr.2,
    intervalIntegral.integral_of_le ht] at hh
  linarith [ha.eqn r hr,ha.eqn t (right_mem_Icc.mpr ht)]

theorem TimePrimitive.pair (ha : TimePrimitive t a u) (hb : TimePrimitive t b v) :
    IntegrableOn (fun z => u z * (b z-b 0)) (Ioc 0 t) ∧
    IntegrableOn (fun z => (a t-a z) * v z) (Ioc 0 t) ∧
    (∫ z in Ioc 0 t, u z * (b z-b 0)) = ∫ z in Ioc 0 t, (a t-a z) * v z := by
  let μ := volume.restrict (Ioc (0:ℝ) t)
  let F := fun x y => if y < x then u x * v y else 0
  have hi : Integrable (Function.uncurry F) (μ.prod μ) :=
    ((show Integrable u μ from ha.int).mul_prod (show Integrable v μ from hb.int)).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hl : (fun x => ∫ y, F x y ∂μ) =ᵐ[μ] fun x => u x * (b x-b 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change (∫ y, (Iio x).indicator (fun y => u x * v y) y ∂μ) = _
    have he : Iio x ∩ Ioc 0 t = Ioo 0 x := by
      ext y; simp only [mem_inter_iff,mem_Iio,mem_Ioc,mem_Ioo]; grind
    rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,he,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,integral_const_mul,hb.eqn x ⟨hx.1.le,hx.2⟩,add_sub_cancel_left]
  have hr : (fun y => ∫ x, F x y ∂μ) =ᵐ[μ] fun y => (a t-a y) * v y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    change (∫ x, (Ioi y).indicator (fun x => u x * v y) x ∂μ) = _
    have he : Ioi y ∩ Ioc 0 t = Ioc y t := by
      ext x; simp only [mem_inter_iff,mem_Ioi,mem_Ioc]; grind
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,he,
      integral_mul_const,ha.tail ⟨hy.1.le,hy.2⟩]
  exact ⟨hi.integral_prod_left.congr hl,hi.integral_prod_right.congr hr,
    (integral_congr_ae hl).symm.trans ((integral_integral_swap hi).trans (integral_congr_ae hr))⟩
end P23081
