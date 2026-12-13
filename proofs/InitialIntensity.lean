import InsertionLaw
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d : ℝ} {f : GasField}

theorem CloudWindow.firstPos (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (hk : excludedCoeff*d ≤ 1/2) (z : GasState) : 0 < firstProfile f d z := by
  apply mul_pos (hw.mild.strictPos hw.time hw.small (left_mem_Icc.mpr hw.time.pos.le) _ _)
  linarith [(scaledInsertion hd z.1).1]

theorem CloudWindow.firstNonnegTest (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hk : excludedCoeff*d ≤ 1/2) {a : GasState → ℝ}
    (ha : Measurable a) (hn : ∀ x, 0 ≤ a x) (hi : Integrable (fun x => firstProfile f d x*a x)) :
    Integrable (particleSum a) (initialEnsemble h e d) ∧
    d^2*(∫ z, particleSum a z ∂initialEnsemble h e d) = ∫ x, firstProfile f d x*a x := by
  have hs (z : Cloud) : 0 ≤ particleSum a z := Finset.sum_nonneg fun _ _ => hn _
  have hu : (fun z => ENNReal.ofReal (particleSum a z)) = markedSum (fun x => ENNReal.ofReal (a x)) := by
    funext z
    exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => hn _)
  have hv (x : GasState) : 0 ≤ firstProfile f d x*a x :=
    mul_nonneg (hw.firstPos hd hk x).le (hn x)
  have he : (∫⁻ z, ENNReal.ofReal (particleSum a z) ∂initialEnsemble h e d) =
      ENNReal.ofReal ((d^2)⁻¹ * ∫ x, firstProfile f d x*a x) := by
    rw [hu,hw.firstMarked hp hd ha.ennreal_ofReal,ENNReal.ofReal_mul (by positivity : 0 ≤ (d^2)⁻¹),
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hv)]
    simp_rw [ENNReal.ofReal_mul (hw.firstPos hd hk _).le]
  have hj : Integrable (particleSum a) (initialEnsemble h e d) := by
    simpa only [ENNReal.toReal_ofReal (hs _)] using
      integrable_toReal_of_lintegral_ne_top (particleSumMeas ha).ennreal_ofReal.aemeasurable
        (he.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hj,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall hs)] at he
  have hh := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hs)
    (mul_nonneg (by positivity) (integral_nonneg hv))).mp he
  rw [hh,mul_inv_cancel_left₀ (by positivity : d^2 ≠ 0)]

theorem CloudWindow.initialIntensity (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (hk : excludedCoeff*d ≤ 1/2) :
    FirstIntensity d (initialEnsemble h e d) (firstProfile f d) := by
  intro a ha hi
  have hj : Integrable (fun x => firstProfile f d x*|a x|) := by
    simpa only [abs_mul,abs_of_pos (hw.firstPos hd hk _)] using hi.abs
  have hr : Integrable (fun x => firstProfile f d x*(|a x|-a x)) := by
    simp_rw [mul_sub]
    exact hj.sub hi
  obtain ⟨h₁,e₁⟩ := hw.firstNonnegTest hp hd hk ha.abs (fun x => abs_nonneg _) hj
  obtain ⟨h₂,e₂⟩ := hw.firstNonnegTest hp hd hk (ha.abs.sub ha)
    (fun x => sub_nonneg.mpr (le_abs_self _)) hr
  have eq : particleSum a = fun z => particleSum (fun x => |a x|) z -
      particleSum (fun x => |a x|-a x) z := by
    funext z
    simp [particleSum,Finset.sum_sub_distrib]
  rw [eq]
  refine ⟨h₁.sub h₂,?_⟩
  rw [integral_sub h₁ h₂,mul_sub,e₁,e₂]
  simp_rw [mul_sub]
  rw [integral_sub hj hi,sub_sub_cancel]
end P23081
