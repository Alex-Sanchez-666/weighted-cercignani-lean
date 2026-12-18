import WeightedTest
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def crossLog (p u : GasState → ℝ) := ∫ z, p z*log (u z)
noncomputable def logTestConst := gasLogConst*(32+2*(tailConst*majorMass))
noncomputable def bridgeScale (δ θ : ℝ) := δ^θ*(1+|log δ|)

variable {T e A B t η K δ θ : ℝ} {h : R3 → ℝ} {f : GasField} {p : GasState → ℝ}

theorem CloudWindow.crossInt (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (hm : Measurable p) (hn : ∀ᵐ z, 0 ≤ p z) (hi : Integrable (fun z => gasWeight t z*p z)) :
    Integrable (fun z => p z*log (gasSection f t z)) := by
  refine (hi.const_mul gasLogConst).mono'
    (hm.mul (hw.mild.sectionMeas t).log).aestronglyMeasurable ?_
  filter_upwards [hn] with z hz
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hz]
  exact (mul_le_mul_of_nonneg_left (hw.logBound ht z) hz).trans_eq (by ring)

theorem ReadoutApproximation.logEstimate (hp : ReadoutApproximation f t η p)
    (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (hk : 0 ≤ K) :
    |crossLog p (gasSection f t) - crossLog (gasSection f t) (gasSection f t)| ≤
    gasLogConst*(2*K*η + 2*exp (-K/16)*(tailConst*majorMass)) := by
  let u := gasSection f t
  have hm : Measurable u := hw.mild.sectionMeas t
  have hn : ∀ᵐ z, 0 ≤ u z := Eventually.of_forall fun z => hw.mild.nonneg t ht _ _
  have hi := hw.crossInt ht hp.meas hp.nonneg hp.momentInt
  have hj := hw.crossInt ht hm hn (hw.weightInt ht)
  have hu : Integrable (fun z => gasWeight t z*|p z-u z|) := by
    have hh := (hp.momentInt.sub (hw.weightInt ht)).abs
    refine hh.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply,u,← mul_sub,abs_mul,abs_of_nonneg (zero_le_one.trans (weightOne t z))]
  unfold crossLog
  rw [← integral_sub hi hj, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hu.const_mul gasLogConst) ?_).trans ?_
  · filter_upwards with z
    rw [Real.norm_eq_abs,← sub_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hw.logBound ht z) (abs_nonneg _)).trans_eq (by unfold u; ring)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hp.weighted hw ht hk) gasLogConstPos.le

theorem logTestConstPos : 0 < logTestConst := by
  have := majorMassNonneg
  have := tailConstPos
  have := gasLogConstPos
  unfold logTestConst
  positivity

theorem ReadoutApproximation.logRate (hp : ReadoutApproximation f t (δ^θ) p)
    (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (hd : δ ∈ Ioc 0 1)
    (hq : θ ∈ Ioc 0 1) :
    |crossLog p (gasSection f t) - crossLog (gasSection f t) (gasSection f t)| ≤
      logTestConst*bridgeScale δ θ := by
  have hl := log_nonpos hd.1.le hd.2
  have hs : exp (-(16*|log δ|)/16) ≤ δ^θ := by
    rw [Real.rpow_def_of_pos hd.1,abs_of_nonpos hl]
    exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonpos_left hq.2 hl])
  have hr := rpow_pos_of_pos hd.1 θ
  refine (hp.logEstimate hw ht (by positivity : 0 ≤ 16*|log δ|)).trans ?_
  unfold logTestConst bridgeScale
  rw [mul_assoc gasLogConst]
  apply mul_le_mul_of_nonneg_left _ gasLogConstPos.le
  have hc := mul_nonneg tailConstPos.le majorMassNonneg
  linarith [mul_le_mul_of_nonneg_right hs hc,
    mul_nonneg (mul_nonneg hr.le (abs_nonneg (log δ))) hc]
end P23081
