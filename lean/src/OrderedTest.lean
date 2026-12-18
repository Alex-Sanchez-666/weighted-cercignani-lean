import PairStatistic
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {P : Measure Cloud} {d : ℝ} {p a : GasTuple s → ℝ}

theorem OrderedDensity.nonnegTest (ho : OrderedDensity P d p) (hp : Measurable p)
    (ha : Measurable a) (hn : ∀ x, 0 ≤ a x) (hi : Integrable (fun x => p x*a x)) :
    Integrable (tupleStat d a) P ∧ (∫ z, tupleStat d a z ∂P) = ∫ x, p x*a x := by
  have hh (z : Cloud) : 0 ≤ tupleStat d a z :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hn _)
  have hb (x) := mul_nonneg (ho.nonneg x) (hn x)
  have he := orderedIntegral P d ha hn
  rw [ho.law,densityLaw,lintegral_withDensity_eq_lintegral_mul volume hp.ennreal_ofReal
    ha.ennreal_ofReal] at he
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (ho.nonneg _)] at he
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hb)] at he
  change _ = ∫⁻ z, ENNReal.ofReal (tupleStat d a z) ∂P at he
  have hj : Integrable (tupleStat d a) P := by
    simpa only [ENNReal.toReal_ofReal (hh _)] using
      integrable_toReal_of_lintegral_ne_top (tupleStatMeas ha d).ennreal_ofReal.aemeasurable
        (he.symm.trans_ne ENNReal.ofReal_ne_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall hh)] at he
  exact ⟨hj,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hh) (integral_nonneg hb)).mp he.symm⟩

theorem OrderedDensity.test (ho : OrderedDensity P d p) (hp : Measurable p)
    (ha : Measurable a) (hi : Integrable (fun x => p x*a x)) :
    Integrable (tupleStat d a) P ∧ (∫ z, tupleStat d a z ∂P) = ∫ x, p x*a x := by
  have hj : Integrable (fun x => p x*|a x|) := by
    simpa only [abs_mul,abs_of_nonneg (ho.nonneg _)] using hi.abs
  have hr : Integrable (fun x => p x*(|a x|-a x)) := by
    simp_rw [mul_sub]
    exact hj.sub hi
  obtain ⟨h₁,e₁⟩ := ho.nonnegTest hp ha.abs (fun x => abs_nonneg _) hj
  obtain ⟨h₂,e₂⟩ := ho.nonnegTest hp (ha.abs.sub ha) (fun x => sub_nonneg.mpr (le_abs_self _)) hr
  have eq : tupleStat d a = fun z => tupleStat d (fun x => |a x|) z -
      tupleStat d (fun x => |a x|-a x) z := by
    funext z
    simp [tupleStat,Finset.sum_sub_distrib,mul_sub]
  rw [eq]
  refine ⟨h₁.sub h₂,?_⟩
  rw [integral_sub h₁ h₂,e₁,e₂]
  simp_rw [mul_sub]
  rw [integral_sub hj hi,sub_sub_cancel]
end P23081
