import MomentShiftBound
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : Vel d → ℝ} {e K U B η a ρ δ A t R p M : ℝ} {n : ℕ}

lemma Balanced.cold_moment (h : Balanced d e R 0 p t)
    (he : moment a η (maxwell (d:=d)) ≤ ENNReal.ofReal M) :
    moment a η (background (d:=d) g 0 p t) ≤ ENNReal.ofReal (t^d*M) := by
  have hp := zero_lt_one.trans_le h.low
  apply le_trans (exp_moment_mono a η (g:=(t^d) • (maxwell (d:=d))) ?_)
  · rw [exp_moment_scale a η (by positivity),ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left he (zero_le _)
  intro x
  simp only [background,zero_smul,add_zero,Pi.smul_apply,smul_eq_mul]
  exact (mul_le_of_le_one_left (cool_pos hp x).le h.cold_le).trans (cool_upper h.low x)

def rare (ρ η R : ℝ) := exp (-ρ*R^η)

theorem HotSupply.moment_estimate (s : HotSupply g e n K U B η)
    (h : Room a η ρ δ B A) (ha : 0 < a) (he : 0 < η)
    (hm : 0 ≤ M) (hh : moment a η (maxwell (d:=d)) ≤ ENNReal.ofReal M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R t : ℝ} {u : Vel d}, ‖u‖ = R →
      Balanced d e R 0 (rare ρ η R) t →
      moment a η (trial g u 0 (rare ρ η R) t) ≤
        ENNReal.ofReal (t^d*M + C * rare (ρ-A) η R) := by
  obtain ⟨T,hT,ht⟩ := s.translated h ha he
  refine ⟨2*T,by positivity,?_⟩
  intro R t u hu hb
  have hp := zero_lt_one.trans_le hb.low
  have h₁ := hb.cold_moment (g:=g) hh
  have hg : Measurable (background g 0 (rare ρ η R) t) := by
    simp only [background,zero_smul,add_zero]
    exact measurable_const.mul (cool_cont _).measurable
  have hj := exp_moment_add a η (s.data.displace u).meas (displaced g (-u))
  have h₂ := hj.trans (add_le_add (ht hu) (ht (show ‖-u‖ = R by rwa [norm_neg])))
  unfold trial trio
  apply (exp_moment_add a η hg _).trans
  rw [exp_moment_scale a η hb.hot.le]
  apply le_trans (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (zero_le _)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hb.hot.le,
    ← ENNReal.ofReal_add (by positivity) (by have := hb.hot; positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  have hr : rare ρ η R * exp (A*R^η) = rare (ρ-A) η R := by
    unfold rare; rw [← exp_add]; congr 1; ring
  rw [← hr]; ring

end P23081.V3

