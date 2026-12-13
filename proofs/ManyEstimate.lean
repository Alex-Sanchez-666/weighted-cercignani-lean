import MovingSampler
open MeasureTheory InformationTheory Real Set Filter
namespace P23081

noncomputable def manyRate (L H : ℝ) :=
  2*(2*logTestConst+fewRate L 1+2*excludedCoeff^2+H)

theorem CloudWindow.partialBudget {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}
    (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) :
    gasBudget f t ∈ Icc 0 (T*budgetRate A*e^2) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) T)] gasProduction f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => (hw.productionBound ⟨hs.1.le,hs.2⟩).2.1
  have hs : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  exact ⟨integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hs hn),
    (setIntegral_mono_set hw.budgetBound.1 hn (Eventually.of_forall fun _ h => hs h)).trans
      hw.budgetBound.2.2⟩

theorem manyEstimate {d θ L H m J J₀ C C₀ G G₀ K R : ℝ}
    (hd : d ∈ Ioc 0 1) (hq : θ ∈ Ioc 0 1) (hl : 1 ≤ L)
    (hm : 1-excludedCoeff*d ≤ m ∧ m ≤ 1) (hr : R ∈ Icc 0 H)
    (he : J = K+m*(C+G)) (he₀ : J₀ = K+m*(C₀+G₀))
    (hg : G ∈ Icc 0 (fewRate L 1*bridgeScale d θ))
    (hg₀ : G₀ ∈ Icc 0 (2*(excludedCoeff*d)^2))
    (hj : |J-J₀-R| ≤ 2*logTestConst*bridgeScale d θ) :
    |C-C₀-R| ≤ manyRate L H*bridgeScale d θ := by
  have hp := hd.1
  have hh : 1/2 ≤ m := by linarith [initialSmall hd,hm.1]
  have hm0 : 0 < m := by linarith
  have hx : d ≤ d^θ := by simpa using Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hq.2
  have hs : d ≤ bridgeScale d θ := hx.trans (le_mul_of_one_le_right
    (by positivity) (by linarith [abs_nonneg (log d)]))
  have hs' : d^2 ≤ bridgeScale d θ := le_trans (by nlinarith [hd.2] : d^2 ≤ d) hs
  have hH := hr.1.trans hr.2
  have hr₀ := mul_nonneg (sub_nonneg.mpr hm.2) hr.1
  have hr₁ := mul_le_mul (show 1-m ≤ bridgeScale d θ by
    linarith [hm.1,mul_le_mul_of_nonneg_right excludedSmall hp.le]) hr.2 hr.1 (hp.le.trans hs)
  have hg₁ := (mul_le_of_le_one_left hg.1 hm.2).trans hg.2
  have hg₂ := (mul_le_of_le_one_left hg₀.1 hm.2).trans hg₀.2
  have hg₃ := mul_le_mul_of_nonneg_left hs' (sq_nonneg excludedCoeff)
  have hg₄ := mul_nonneg hm0.le hg.1
  have hg₅ := mul_nonneg hm0.le hg₀.1
  have hk : 0 ≤ manyRate L H*bridgeScale d θ := by
    have := logTestConstPos
    have := fewRatePositive hl (by norm_num : (0:ℝ) ≤ 1)
    have := hp.trans_le hs
    unfold manyRate
    positivity
  have hn := mul_le_mul_of_nonneg_right hh hk
  apply le_of_mul_le_mul_left _ hm0
  rw [← abs_of_pos hm0,← abs_mul,abs_of_pos hm0]
  unfold manyRate at hn ⊢
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hj).1],by linarith [(abs_le.mp hj).2]⟩
end P23081
