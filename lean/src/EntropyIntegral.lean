import EntropyFit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {W P Q D : ℝ → ℝ} {γ k A R : ℝ} {f g : Vel d → ℝ}

theorem Fits.field (fit : Fits W P Q D γ k) (hw : ∀ x, 0 ≤ x → 0 ≤ W x)
    (hP : Profile P) (hQ : Profile Q)
    (h : RatioBound f g R A D) (hD : ∀ s, 1 ≤ s → 1 ≤ D s) (hA : 2 ≤ A)
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (v : Vel d) :
    ENNReal.ofReal (W ‖v‖ * maxwell v * phi (f v / maxwell v)) ≤
      ENNReal.ofReal (4*coreFee d A R*k) * weighted f (wt P) v +
      ENNReal.ofReal (coreFee d A R*k) * (wt Q ‖v‖ * hotSlice f R g v) +
      ENNReal.ofReal k * spikeField γ f A v := by
  have hs : 0 ≤ coreFee d A R := by linarith [core_large d hA R]
  have hk := fit.pos
  rw [mul_assoc]
  apply le_trans (ENNReal.ofReal_le_ofReal (fit.density hw h hD hA hf hg v))
  apply le_trans ENNReal.ofReal_add_le
  refine add_le_add ?_ ?_
  swap
  · rw [ENNReal.ofReal_mul hk.le,spikeField_ofReal]
  refine le_trans ENNReal.ofReal_add_le (add_le_add ?_ ?_)
  · rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (hP.pos _ (le_max_left _ _)).le]
    exact le_rfl
  · rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (hQ.pos _ (le_max_left _ _)).le,
      hotSlice_ofReal f g hg]
    exact le_rfl

theorem Fits.entropy (fit : Fits W P Q D γ k) (hw : ∀ x, 0 ≤ x → 0 ≤ W x)
    (hP : Profile P) (hQ : Profile Q)
    (h : RatioBound f g R A D) (hD : ∀ s, 1 ≤ s → 1 ≤ D s) (hA : 2 ≤ A)
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (hm : Measurable f) (hn : Measurable g) :
    V3.entropy W f ≤
      ENNReal.ofReal (4*coreFee d A R*k) * normCost f (wt P) +
      ENNReal.ofReal (coreFee d A R*k) * fund Q R f g +
      ENNReal.ofReal k * spikeCost γ f A := by
  refine (lintegral_mono (μ:=volume) (fit.field hw hP hQ h hD hA hf hg)).trans ?_
  have h₁ := weighted_meas hm hP.wt_meas
  have h₂ : Measurable (fun v : Vel d => wt Q ‖v‖ * hotSlice f R g v) :=
    (hQ.wt_meas.comp measurable_norm).mul (hotSlice_meas hm R hn)
  rw [lintegral_add_left ((measurable_const.mul h₁).add (measurable_const.mul h₂)),
    lintegral_add_left (measurable_const.mul h₁),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact le_rfl

end P23081.V3

