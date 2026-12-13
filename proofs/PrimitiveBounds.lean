import ManySamples
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem shortSteps {T δ : ℝ} (hT : 0 ≤ T) (hd : 0 < δ) {F H : ℝ → ℝ}
    (h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b-a < δ →
      |F b-F a| ≤ H b-H a) : |F T-F 0| ≤ H T-H 0 := by
  have he (n : ℕ) : ∀ b : ℝ, 0 ≤ b → b ≤ T → b < n*δ → |F b-F 0| ≤ H b-H 0 := by
    induction n with
    | zero => intro b hb _ hlt; simp at hlt; linarith
    | succ n ih =>
      intro b hb ht hlt
      push_cast at hlt
      by_cases hs : b < δ
      · exact h 0 b le_rfl hb ht (by linarith)
      let a := b-δ
      have hx : 0 ≤ a := sub_nonneg.mpr (le_of_not_gt hs)
      have hy : a < n*δ := by unfold a; linarith
      obtain ⟨c,hc,hk⟩ := exists_between (lt_min hy (show a < b by unfold a; linarith))
      obtain ⟨hu,hv⟩ := lt_min_iff.mp hk
      have hn := hx.trans hc.le
      exact (abs_sub_le (F b) (F c) (F 0)).trans (by
        linarith [ih c hn (hv.le.trans ht) hu,h c b hn hv.le ht (by unfold a at hc; linarith)])
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  exact he n T hT le_rfl ((div_lt_iff₀ hd).mp hn)

noncomputable def primitive (g : ℝ → ℝ) (t : ℝ) := ∫ r in Ioc 0 t, g r

theorem primitiveSub {T a b : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    primitive g b - primitive g a = ∫ r in Ioc a b, g r := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr
    (hg.mono_set (Ioc_subset_Ioc_right (hab.trans hb)))
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hg.mono_set (Ioc_subset_Ioc ha hb))
  have he := intervalIntegral.integral_add_adjacent_intervals hi hj
  rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (ha.trans hab)] at he
  unfold primitive
  linarith

theorem primitiveContinuous {T : ℝ} {g : ℝ → ℝ} (hT : 0 ≤ T) (hg : IntegrableOn g (Ioc 0 T)) :
    ContinuousOn (primitive g) (Icc 0 T) := by
  have hi : IntegrableOn g (uIcc 0 T) := by
    rw [uIcc_of_le hT,integrableOn_Icc_iff_integrableOn_Ioc]
    exact hg
  have he := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hT] at he
  exact he.congr (fun x hx => (intervalIntegral.integral_of_le hx.1).symm)

@[simp] theorem primitiveZero (g : ℝ → ℝ) : primitive g 0 = 0 := by simp [primitive]
end P23081
