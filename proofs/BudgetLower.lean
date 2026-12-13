import CollisionGap
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def localDissRate (R d : ℝ) := d*(jumpGap R d ^ 2/(4*gasRadius^2))
noncomputable def innerSpace := Metric.closedBall (0 : R3) 1
noncomputable def regionRate (S : Set Phase) (R d : ℝ) :=
  localDissRate R d*base.real S*volume.real innerSpace

variable {T e A B t R d : ℝ} {h : R3 → ℝ} {f : GasField} {S : Set Phase}
theorem GasRegion.ratePos (hr : GasRegion h S R d) : 0 < regionRate S R d := by
  have hm : 0 < volume.real innerSpace := by
    apply ENNReal.toReal_pos _ measure_closedBall_lt_top.ne
    have hpos : 0 < volume (Metric.ball (0 : R3) 1) :=
      Metric.isOpen_ball.measure_pos _ ⟨0,Metric.mem_ball_self (by norm_num)⟩
    exact (hpos.trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
  exact mul_pos (mul_pos (mul_pos hr.gap (div_pos (pow_pos (jumpGapPos R hr.gap) 2)
    (mul_pos (by norm_num) (pow_pos gasRadiusPos 2)))) hr.mass) hm

variable (hw : CloudWindow h T e A B f) (hr : GasRegion h S R d)
    (he : 0 < e) (ha : 0 < A) (hb : 0 < B) (hs : 2*pairError A B T e ≤ jumpGap R d)
include hw hr he ha hb hs

theorem hardTermLower (ht : t ∈ Icc 0 T) {x : R3} (hx : ‖x‖ ≤ 1)
    {z : Phase} (hz : z ∈ S) : localDissRate R d*e^2 ≤ hardTerm f t x z := by
  have hp (v w : R3) : 0 < f t x v*f t x w :=
    mul_pos (hw.mild.strictPos hw.time hw.small ht _ _) (hw.mild.strictPos hw.time hw.small ht _ _)
  have hu (v w : R3) : f t x v*f t x w ≤ gasRadius^2 := by
    rw [sq]
    exact mul_le_mul (hw.pointBound ht x v) (hw.pointBound ht x w) (hw.mild.nonneg t ht x w)
      gasRadiusPos.le
  have hd := dissLowerSquare (hp z.1.1 z.1.2) (hp (z.1.1+jump z) (z.1.2-jump z)) (hu _ _) (hu _ _)
  have hh := pow_le_pow_left₀ (mul_pos (jumpGapPos R hr.gap) he).le
    (hw.jumpLower hr he ha hb ht hs hx hz) 2
  rw [sq_abs] at hh
  have hl := (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 4*gasRadius^2)).trans hd
  have hk := (hr.bounds z hz).2.1
  refine le_trans (le_of_eq ?_) (mul_le_mul hk hl (by positivity) (hr.gap.le.trans hk))
  unfold localDissRate
  ring

theorem productionLower (ht : t ∈ Icc 0 T) : regionRate S R d * e^2 ≤ gasProduction f t := by
  have hx (x : R3) (h : x ∈ innerSpace) :
      localDissRate R d*e^2*base.real S ≤ D hardSection (f t x) := by
    have hi := (hw.hardIntegral ht x).1
    have hh : ‖x‖ ≤ 1 := by simpa [innerSpace,Metric.mem_closedBall] using h
    rw [hardFormula]
    exact (setIntegral_ge_of_const_le hr.meas hr.finite
      (fun z hz => hardTermLower hw hr he ha hb hs ht hh hz) hi.integrableOn).trans
      (setIntegral_le_integral hi ((hw.hardBound ht x).mono fun _ hz => hz.1))
  have hi := (hw.productionBound ht).1
  have hu := setIntegral_ge_of_const_le (show MeasurableSet innerSpace from measurableSet_closedBall)
    measure_closedBall_lt_top.ne hx hi.integrableOn
  refine le_trans (le_of_eq ?_) (hu.trans (setIntegral_le_integral hi
    (Eventually.of_forall fun x => (hw.hardIntegral ht x).2.1)))
  unfold regionRate
  ring

theorem budgetLower : T*regionRate S R d * e^2 ≤ gasBudget f T := by
  have hi := hw.budgetBound.1
  have hu := setIntegral_ge_of_const_le measurableSet_Ioc (measure_Ioc_lt_top.ne)
    (fun t (ht : t ∈ Ioc 0 T) => productionLower hw hr he ha hb hs ⟨ht.1.le,ht.2⟩) hi
  refine le_trans (le_of_eq ?_) hu
  simp [Measure.real,Real.volume_Ioc,hw.time.pos.le]
  ring
end P23081
