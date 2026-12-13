import PathTupleKL
open MeasureTheory Real Set Filter Metric
namespace P23081
variable {h : R3 → ℝ} {T e A B t d : ℝ} {f : GasField}

noncomputable def spatialCap := gasRadius * ∫ v, wide v
noncomputable def ballCap := π*4/3*spatialCap

theorem ballCapNonneg : 0 ≤ ballCap := by
  have hw : 0 ≤ ∫ v, wide v := integral_nonneg fun v => (exp_pos _).le
  have := gasRadiusPos
  unfold ballCap spatialCap
  positivity

theorem CloudWindow.spatialBound (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (x : R3) :
    (∫ v, f t x v) ≤ spatialCap := by
  have hm : Measurable (fun v => f t x v) :=
    (hw.mild.sectionMeas t).comp (measurable_const.prodMk measurable_id)
  have hb (v : R3) : |f t x v| ≤ gasRadius*wide v := by
    refine (hw.mild.control.bound t ht x v).trans (mul_le_mul_of_nonneg_left ?_ gasRadiusPos.le)
    apply exp_le_exp.mpr
    have ha := decayLower (ht.2.trans hw.time.small)
    have hc : ‖v‖^2 ≤ cloudY t x v := le_add_of_nonneg_left (sq_nonneg _)
    nlinarith [cloudYNonneg t x v]
  have hi := wideInt.const_mul gasRadius
  have hj := hi.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hb v)
  unfold spatialCap
  rw [← integral_const_mul]
  exact integral_mono hj hi fun v => (le_abs_self _).trans (hb v)

theorem CloudWindow.spatialBall (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (hd : 0 ≤ d) (y : R3) :
    (profileLaw (gasSection f t)).real (closedBall y d ×ˢ (univ : Set R3)) ≤ ballCap*d^3 := by
  have hn (z : GasState) : 0 ≤ gasSection f t z := hw.mild.nonneg t ht _ _
  have hi : Integrable (gasSection f t) ((volume : Measure R3).prod volume) := hw.sectionInt ht
  change (densityLaw ((volume : Measure R3).prod volume) (gasSection f t)).real _ ≤ _
  rw [densityEvent hn hi (measurableSet_closedBall.prod MeasurableSet.univ),
    setIntegral_prod _ hi.integrableOn]
  simp only [Measure.restrict_univ]
  refine (setIntegral_mono_on hi.integral_prod_left.integrableOn
    (integrableOn_const (C := spatialCap) (isCompact_closedBall y d).measure_lt_top.ne)
    measurableSet_closedBall (fun x _ => hw.spatialBound ht x)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Measure.real,EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hd,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3),ballCap]
  ring
end P23081
