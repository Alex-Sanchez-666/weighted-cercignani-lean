import KernelExchange
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

structure TailWindow (K : Kernel) (k H R D : ℝ) (w : ℝ → ℝ) : Prop where
  high : 1 ≤ H
  radius : 1 ≤ R
  cost : 0 < D
  meas : Measurable w
  width : ∀ r ≥ R, w r ∈ Ioc 0 (1/2:ℝ)
  shift : ∀ r ≥ R, H*π ≤ r*w r
  lower : ∀ r ≥ R, ∀ t ∈ Ioc (w r) (2*w r),
    r^k/(w r*(2*π)) ≤ D*(r^K.γ * |folded K.b t|)

noncomputable def windowRate (k R : ℝ) (w : ℝ → ℝ) (r t : ℝ) :=
  if R ≤ r ∧ t ∈ Ioc (w r) (2*w r) then r^k/(w r*(2*π)) else 0

noncomputable def windowRatio (K : Kernel) (k R : ℝ) (w : ℝ → ℝ) (r t : ℝ) :=
  windowRate k R w r t / (r^K.γ * |folded K.b t|)

theorem windowRateMeas (hw : Measurable w) (k R : ℝ) :
    Measurable (Function.uncurry (windowRate k R w)) := by
  have hm : MeasurableSet {p : ℝ × ℝ | R ≤ p.1 ∧ p.2 ∈ Ioc (w p.1) (2*w p.1)} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt (hw.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (by fun_prop)))
  unfold Function.uncurry windowRate
  exact Measurable.ite hm (by fun_prop) measurable_const

theorem windowRatioMeas (hw : Measurable w) (K : Kernel) (k R : ℝ) :
    Measurable (Function.uncurry (windowRatio K k R w)) := by
  have hb := K.meas
  exact (windowRateMeas hw k R).div (by unfold folded; fun_prop)

theorem TailWindow.ratio (h : TailWindow K k H R D w) (hr : 0 ≤ r) (t : ℝ) :
    windowRatio K k R w r t ∈ Icc 0 D ∧
    (r^K.γ * |folded K.b t|)*windowRatio K k R w r t = windowRate k R w r t := by
  unfold windowRatio windowRate
  split
  · next he =>
      have hu := h.lower r he.1 t he.2
      have hp := h.cost
      have hw := (h.width r he.1).1
      have h0 := zero_lt_one.trans_le (h.radius.trans he.1)
      have hv : 0 < r^k/(w r*(2*π)) := by positivity
      have hh := pos_of_mul_pos_right (hv.trans_le hu) hp.le
      exact ⟨⟨by positivity,(div_le_iff₀ hh).mpr hu⟩,mul_div_cancel₀ _ hh.ne'⟩
  simp [h.cost.le]
end P23081
