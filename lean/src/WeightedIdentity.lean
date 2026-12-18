import LogPrefactor
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

variable {k a b q : ℝ} {g : ℝ → ℝ}

theorem weightedIdentity {f : R3 → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hc : HasCompactSupport (f-M)) (q : ℝ) :
    weightedH q f - weightedH q M =
      (∫ x, speed x^q*f x*log (f x/M x)) +
      (∫ x, (f x-M x)*speed x^q)*logPrefactor -
      (∫ x, (f x-M x)*(‖x‖^2*speed x^q))/2 := by
  have hm : Continuous M := by unfold M gaussian; fun_prop
  have hs := speedPowerContinuous q
  have h₁ : Integrable (fun x => speed x^q*f x*log (f x/M x)) := by
    apply ((hs.mul hf).mul ((hf.div hm (fun x => (Mpos x).ne')).log
      (fun x => (div_pos (hp x) (Mpos x)).ne'))).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hc
    intro x hx
    have he : f x = M x := sub_eq_zero.mp (not_ne_iff.mp fun h => hx (subset_tsupport (f-M) h))
    simp [he,div_self (Mpos x).ne']
  have h₂ : Integrable (fun x => (f x-M x)*speed x^q) :=
    ((hf.sub hm).mul hs).integrable_of_hasCompactSupport (hc.mul_right)
  have h₃ : Integrable (fun x => (f x-M x)*(‖x‖^2*speed x^q)) :=
    ((hf.sub hm).mul ((continuous_norm.pow 2).mul hs)).integrable_of_hasCompactSupport hc.mul_right
  unfold weightedH
  rw [sub_eq_iff_eq_add,← integral_mul_const,← integral_div,
    ← integral_add h₁ (h₂.mul_const logPrefactor),
    ← integral_sub (f := fun x => speed x^q*f x*log (f x/M x)+(f x-M x)*speed x^q*logPrefactor) (h₁.add (h₂.mul_const logPrefactor)) (h₃.div_const 2),
    ← integral_add (f := fun x => speed x^q*f x*log (f x/M x)+(f x-M x)*speed x^q*logPrefactor-(f x-M x)*(‖x‖^2*speed x^q)/2) ((h₁.add (h₂.mul_const logPrefactor)).sub (h₃.div_const 2)) (weightedMaxwellInt q)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.add_apply,Pi.sub_apply,log_div (hp x).ne' (Mpos x).ne',logMaxwellEq]
  ring
end P23081
