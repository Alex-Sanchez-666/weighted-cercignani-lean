import TupleFluctuation
open MeasureTheory Real Set Filter
namespace P23081
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
noncomputable def selected (P : Measure X) (w K : X → ℝ) :=
  (∫ z, w z*K z ∂P)/(∫ z, w z ∂P)

theorem selectionChange {w K : X → ℝ} (hw : Integrable w P) (hn : ∀ z, 0 ≤ w z)
    (hm : Measurable K) (hk : ∀ z, K z ∈ Icc (0:ℝ) 1) :
    |selected P w K - ∫ z, K z ∂P| ≤ 2*∫ z, |w z-1| ∂P := by
  have hu : Integrable K P := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hk z).1]; exact (hk z).2)
  have hl (z) : 0 ≤ w z*K z := mul_nonneg (hn z) (hk z).1
  have he (z) : w z*K z ≤ w z := mul_le_of_le_one_right (hn z) (hk z).2
  have hi : Integrable (fun z => w z*K z) P := hw.mono'
    (hw.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hl z)]; exact he z)
  have hj : Integrable (fun z => |w z-1|) P := (hw.sub (integrable_const _)).abs
  let m := ∫ z, w z ∂P
  let a := ∫ z, w z*K z ∂P
  have ha : 0 ≤ a := integral_nonneg hl
  have hb : a ≤ m := integral_mono hi hw he
  have hc : |m-1| ≤ ∫ z, |w z-1| ∂P := by
    simpa [m,integral_sub hw (integrable_const (1:ℝ))] using
      (abs_integral_le_integral_abs (μ := P) (f := fun z => w z-1))
  have hd : |a/m-a| ≤ |m-1| := by
    by_cases h : m = 0
    · rw [show a = 0 by linarith]
      simp
    have hp : 0 < m := lt_of_le_of_ne (ha.trans hb) (Ne.symm h)
    rw [show a/m-a = a/m*(1-m) by field_simp,abs_mul,abs_sub_comm 1,abs_of_nonneg (div_nonneg ha hp.le)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hp).mpr hb)
  have hf : |a - ∫ z, K z ∂P| ≤ ∫ z, |w z-1| ∂P := by
    unfold a
    rw [← integral_sub hi hu]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono (hi.sub hu).abs hj
    intro z
    change |w z*K z - K z| ≤ _
    rw [← sub_one_mul,abs_mul,abs_of_nonneg (hk z).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hk z).2
  exact (abs_sub_le (a/m) a _).trans (by linarith)
end P23081
