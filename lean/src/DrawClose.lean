import DrawData
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

variable {p u : GasTuple s → ℝ}

lemma DrawData.L1 (a : DrawData f t δ θ p u)
    (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (hd : δ ∈ Ioc 0 1) (hs : 1 ≤ s) (hu : (s:ℝ) ≤ |log δ|) :
    (∫ x, |u x-tupleDensity f t x|) ≤ drawMult*δ^(drawEx θ) := by
  have hi := (a.int.sub a.pp).abs
  have hj := (a.pp.sub (hw.tupleInt ht s)).abs
  refine (integral_mono ((a.int.sub (hw.tupleInt ht s)).abs) (hi.add hj)
    (fun x => abs_sub_le _ (p x) _)).trans ?_
  rw [integral_add' hi hj]
  have h1 := (draw_rate' hd hu hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (min_le_right θ (1/3))) drawConstant_pos.le)
  have h2 := a.approx.trans (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (min_le_left θ (1/3)))
  unfold drawMult drawEx
  simp only [Pi.sub_apply]
  linarith [a.near]

lemma DrawData.extra (a : DrawData f t δ θ p u) (hw : CloudWindow h T e A B f)
    (hp : GasProfile h) (ht : t ∈ Icc 0 T) (hd : δ ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1)
    (hu : (s:ℝ) ≤ |log δ|) :
    (∫ x, tupleWeight t x*u x)-(∫ x : GasTuple s, tupleWeight t x*tupleDensity f t x) ≤
      drawMoment*bridgeScale δ (drawEx θ) := by
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  have hu' : (∫ z, gasWeight 0 z*gasSection f 0 z) ≤ |tailConst*majorMass| := by
    have hx := integral_mono (hw.weightInt hz) ((gasMajorIntegral 0).1.const_mul tailConst)
      (hw.weightPoint hz)
    rw [integral_const_mul,(gasMajorIntegral 0).2] at hx
    exact hx.trans (le_abs_self _)
  refine le_trans (show _ ≤ excludedCoeff*δ*
    (∫ x : GasTuple s, tupleWeight t x*tupleDensity f t x) by linarith [a.average]) ?_
  rw [hw.tupleMomentEq hp ht s,drawMoment,bridgeScale]
  have hc := excludedPos
  have hp' := hd.1
  have he : δ ≤ δ^(drawEx θ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (drawEx_range hq).2
  calc
    _ ≤ excludedCoeff*δ*(s*|tailConst*majorMass|) := by gcongr
    _ = excludedCoeff*|tailConst*majorMass| * (δ*(s:ℝ)) := by ring
    _ ≤ _ := by gcongr; linarith

end P23081.V3

