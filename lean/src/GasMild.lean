import GasPositive
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem backCompose (t s r : ℝ) (x v : R3) :
    back s r (back t s x v) v = back t r x v := by
  unfold back
  rw [sub_sub,← add_smul,show t-s+(s-r) = t-r by ring]

structure GasMild (h : R3 → ℝ) (e T : ℝ) (f : GasField) : Prop where
  control : GasControl f T gasRadius
  nonneg : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v
  law : ∀ t ∈ Icc 0 T, ∀ x v, f t x v =
    initialCloud h e (back t 0 x v) v + duhamel f f t x v

variable {T e : ℝ} {h : R3 → ℝ} {f g : GasField}
theorem gasMildExists (ht : GasTime T) (hm : Measurable h) (he : ∀ v, |e*h v| ≤ 1/2) :
    ∃ f, GasMild h e T f := by
  obtain ⟨u,hb,hu⟩ := gasFixed ht hm he
  have hn (t : ℝ) (ha : t ∈ Icc 0 T) (x v : R3) : 0 ≤ u t x v := by
    let p := fun s => u s (back t s x v) v
    have hc : 0 ≤ initialCloud h e (back t 0 x v) v := by
      apply mul_nonneg (freePositive _ _ _).le
      unfold perturb
      linarith [(abs_le.mp (he v)).1]
    suffices 0 ≤ p t by simpa [p,back] using this
    apply positivePrimitive ha.1 hc (alongInt hb.plus hb.plus ht.small ha x v)
    · intro s hs
      have hst : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ha.2⟩
      unfold p
      rw [hu s hst,gasStep,if_pos hst]
      simp only [duhamel,backCompose]
    · intro s _ hs
      exact gainSign hs
  refine ⟨gasPlus u,hb.plus,fun _ _ _ _ => le_max_right _ _,fun t ha x v => ?_⟩
  calc
    _ = u t x v := max_eq_left (hn t ha x v)
    _ = _ := by rw [hu t ha,gasStep,if_pos ha]

theorem GasMild.unique (ht : GasTime T) (hf : GasMild h e T f) (hg : GasMild h e T g) :
    ∀ t ∈ Icc 0 T, ∀ x v, f t x v = g t x v := by
  have hu (n : ℕ) : GasBound (f-g) T (2*gasRadius*(1/2)^n) := by
    induction n with
    | zero =>
      intro t ha x v
      simp only [Pi.sub_apply,pow_zero,mul_one]
      exact (abs_sub _ _).trans ((add_le_add (hf.control.bound t ha x v)
        (hg.control.bound t ha x v)).trans_eq (by ring))
    | succ n ih =>
      have := gasRadiusPos
      have hd := gasSub hf.control.meas hg.control.meas (by positivity) ih
      intro t ha x v
      simp only [Pi.sub_apply,hf.law t ha,hg.law t ha,add_sub_add_left_eq_sub]
      refine (duhamelDiff hf.control hg.control hd ht.small t ha x v).trans ?_
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right ht.rate hd.pos]
  intro t ha x v
  have hp : Tendsto (fun n : ℕ => 2*gasRadius*(1/2)^n*envelopeY t x v) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num)).const_mul (2*gasRadius)).mul_const (envelopeY t x v)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hp
    (Eventually.of_forall fun n => hu n t ha x v)))
end P23081
