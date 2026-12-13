import GasStability
open MeasureTheory Real Set Filter Topology
namespace P23081

theorem gasRateBound {T : ℝ} (ht : GasTime T) : gasRate T ≤ 2*gasConstant*√T := by
  have hs : T ≤ √T := by
    nlinarith [sq_sqrt ht.pos.le,ht.pos,ht.small,sqrt_nonneg T]
  unfold gasRate
  linarith [mul_le_mul_of_nonneg_left hs gasConstantNonneg]

theorem cloudNorm {h : R3 → ℝ} (hp : GasProfile h) :
    ∃ U δ A B : ℝ, 0 < U ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧
    ∀ T ∈ Ioc 0 U, ∀ e ∈ Ioc 0 δ, ∃ f, GasMild h e T f ∧
      (∀ g, GasMild h e T g → ∀ t ∈ Icc 0 T, ∀ x v, f t x v = g t x v) ∧
      GasBound (f-freeCloud) T (A*e) ∧
      GasBound (fun t x v => (f t x v-freeCloud t x v)/e-freeCloud t x v*h v) T (B*√T) := by
  obtain ⟨U,hu,hU⟩ := gasTimeExists
  obtain ⟨K,hK⟩ := hp.compact.exists_bound_of_continuous hp.smooth.continuous
  let H := |K|+1
  have hh (v : R3) : |h v| ≤ H := by
    have hv := hK v
    rw [Real.norm_eq_abs] at hv
    unfold H
    linarith [le_abs_self K]
  have hH : 0 < H := by unfold H; positivity
  have hr := gasRadiusPos
  have hc := cloudConstPos
  have hg := gasConstantNonneg
  refine ⟨U,1/2/H,2*cloudConst*H,8*gasConstant*gasRadius*cloudConst*H+1,
    hu,by positivity,by positivity,by positivity,fun T ht e he => ?_⟩
  have he0 := he.1
  have ha (v : R3) : |e*h v| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos he0]
    exact (mul_le_mul_of_nonneg_left (hh v) he0.le).trans ((le_div_iff₀ hH).mp he.2)
  have hw := hU T ht
  obtain ⟨f,hf⟩ := gasMildExists hw hp.smooth.continuous.measurable ha
  refine ⟨f,hf,fun g hq => hf.unique hw hq,?_,?_⟩
  · convert hf.close hw hH.le hh using 1
    rw [abs_of_pos he0]; ring
  intro t hs x v
  refine (hf.firstOrder hw hH.le hh he0 t hs x v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith [mul_le_mul_of_nonneg_right (gasRateBound hw)
    (show 0 ≤ 4*gasRadius*cloudConst*H by positivity),sqrt_nonneg T]
end P23081
