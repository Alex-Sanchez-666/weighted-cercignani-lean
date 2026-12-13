import GasLoss
open MeasureTheory Real Set Filter
namespace P23081

theorem decayComparison {t c k : ℝ} {p q : ℝ → ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hq : IntegrableOn q (Ioc 0 t))
    (hp : ∀ s ∈ Icc 0 t, p s = c + ∫ r in Ioc 0 s, q r)
    (hl : ∀ s ∈ Icc 0 t, -k*p s ≤ q s) : c*exp (-k*t) ≤ p t := by
  let b := fun s : ℝ => c*exp (-k*s)
  let d := fun s : ℝ => -k*b s
  have hd (s : ℝ) : HasDerivAt b (d s) s := by
    unfold b d
    convert (((hasDerivAt_id' s).const_mul (-k)).exp.const_mul c) using 1
    unfold b
    ring
  have hi (s : ℝ) : IntervalIntegrable d volume 0 s :=
    (show Continuous d by unfold d b; fun_prop).intervalIntegrable _ _
  change b t ≤ p t
  apply sub_nonneg.mp
  refine positivePrimitive (p := fun s => p s-b s) (q := fun s => q s-d s)
    ht (le_refl 0) (hq.sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hi t))) ?_ ?_
  · intro s hs
    have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hi s)
    rw [intervalIntegral.integral_of_le hs.1,show b 0 = c by simp [b]] at ha
    dsimp only
    rw [integral_sub (hq.mono_set (Ioc_subset_Ioc_right hs.2))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp (hi s)),ha,hp s hs]
    ring
  intro s hs hu
  exact sub_nonneg.mpr ((mul_le_mul_of_nonpos_left (sub_nonpos.mp hu) (neg_nonpos.mpr hk)).trans
    (hl s hs))

variable {T e t : ℝ} {h : R3 → ℝ} {f : GasField}
theorem GasMild.attenuation (hf : GasMild h e T f) (hT : GasTime T) (ht : t ∈ Icc 0 T)
    (x v : R3) :
    initialCloud h e (back t 0 x v) v * exp (-(lossCoeff*speed v)*t) ≤ f t x v := by
  let p := fun s => f s (back t s x v) v
  suffices initialCloud h e (back t 0 x v) v * exp (-(lossCoeff*speed v)*t) ≤ p t by
    simpa [p,back] using this
  apply decayComparison ht.1 (mul_nonneg lossCoeffNonneg (speed_pos v).le)
    (alongInt hf.control hf.control hT.small ht x v)
  · intro s hs
    unfold p
    rw [hf.law s ⟨hs.1,hs.2.trans ht.2⟩]
    simp only [duhamel,backCompose]
  intro s hs
  exact hf.qLower hT ⟨hs.1,hs.2.trans ht.2⟩ (back t s x v) v

theorem GasMild.gaussianLower (hf : GasMild h e T f) (hT : GasTime T) (he : ∀ v, |e*h v| ≤ 1/2)
    (ht : t ∈ Icc 0 T) (x v : R3) :
    1/2 * freeCloud t x v * exp (-lossCoeff*t*speed v) ≤ f t x v := by
  refine le_trans ?_ (hf.attenuation hT ht x v)
  rw [initialCloud,(cloudTravel t 0 x v).2,show -lossCoeff*t*speed v = -(lossCoeff*speed v)*t by ring]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [mul_comm (1/2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (freePositive _ _ _).le
  unfold perturb
  linarith [(abs_le.mp (he v)).1]

theorem GasMild.strictPos (hf : GasMild h e T f) (hT : GasTime T) (he : ∀ v, |e*h v| ≤ 1/2)
    (ht : t ∈ Icc 0 T) (x v : R3) : 0 < f t x v :=
  lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (freePositive _ _ _)) (exp_pos _))
    (hf.gaussianLower hT he ht x v)
end P23081
