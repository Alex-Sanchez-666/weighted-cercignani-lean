import TiltTail
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}
variable {η ρ R K D H : ℝ} {S : Set (R3 × R3)}

theorem gasPartnerFour (w : R3) : gasPartner w ≤ 4 := by
  unfold gasPartner speed
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  nlinarith [add_one_le_exp (5/16*‖w‖^2),sq_nonneg (‖w‖-1)]

theorem rowPenalty (hm : MeasurableSet S) (hk : 0 ≤ K)
    (hs : (surface.prod volume) S ≤ ENNReal.ofReal K)
    {g : R3 → R3 → ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hg : ∀ᵐ w, ∀ᵐ n ∂surface, |g w n| ≤ D * gasPartner w ∧
      ((n,w) ∉ S → |g w n| ≤ H * gasPartner w)) :
    |∫ w, ∫ n, g w n ∂surface| ≤ H * treeRate + K*(D*4) := by
  let F := S.indicator (fun _ => D*4)
  have hi : Integrable F (surface.prod volume) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs))
  have hj := (gasPartnerInt.const_mul H).const_mul (surface.real univ)
  have he : (∫ w, surface.real univ * (H * gasPartner w) + ∫ n, F (n,w) ∂surface) ≤
      H*treeRate + K*(D*4) := by
    rw [integral_add hj hi.integral_prod_right,← integral_prod_symm _ hi,integral_const_mul,
      integral_const_mul,treeRate,show F = S.indicator (fun _ => D*4) from rfl,
      integral_indicator_const _ hm,smul_eq_mul,mul_left_comm (surface.real univ) H]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hk)
  refine abs_integral_le_integral_abs.trans (le_trans ?_ he)
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hj.add hi.integral_prod_right) ?_
  filter_upwards [hg,hi.prod_left_ae] with w hw hF
  change |∫ n, g w n ∂surface| ≤ surface.real univ * (H * gasPartner w) + ∫ n, F (n,w) ∂surface
  rw [← smul_eq_mul,← integral_const,← integral_add (integrable_const _) hF]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((integrable_const _).add hF) ?_)
  filter_upwards [hw] with n hn
  change |g w n| ≤ H*gasPartner w + F (n,w)
  unfold F
  by_cases hh : (n,w) ∈ S
  · rw [indicator_of_mem hh]
    exact hn.1.trans ((mul_le_mul_of_nonneg_left (gasPartnerFour w) hD).trans
      (le_add_of_nonneg_left (mul_nonneg hH (mul_nonneg (speed_pos _).le (exp_pos _).le))))
  rw [indicator_of_notMem hh,add_zero]
  exact hn.2 hh
end P23081
