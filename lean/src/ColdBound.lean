import LandauLower
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {R γ : ℝ}

def iceMass (d : ℕ) :=
  ∫⁻ v : Vel d, ENNReal.ofReal (‖v‖^2 * exp (-(1/8)*‖v‖^2))

lemma iceMass_fin [NeZero d] : iceMass d ≠ ⊤ := by
  have hp : -(d:ℝ) < 2 := by linarith [show 0 ≤ (d:ℝ) by positivity]
  have hi := gaussian_moment hp (by norm_num : (0:ℝ) < 1/8)
  simp only [Real.rpow_two] at hi
  rw [iceMass,← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun v => by
    dsimp only; positivity)]
  exact ENNReal.ofReal_ne_top

def ice (R : ℝ) := ENNReal.ofReal (exp (-(1/8)*R^2))

theorem cold_bound (hR : 0 ≤ R) (d : ℕ) : cold d R ≤ ice R * iceMass d := by
  rw [ice,iceMass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  split_ifs with hv
  · rw [← ENNReal.ofReal_mul (by positivity),mul_left_comm,← exp_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by nlinarith)) (sq_nonneg _))
  exact zero_le _

theorem freeze_power (γ : ℝ) : ∀ᶠ R : ℝ in atTop,
    ENNReal.ofReal (power γ R) * ice R ≤ 1 := by
  have hl := stretch_small (by norm_num : (0:ℝ) < 1/8) (by norm_num : (0:ℝ) < 2) γ
  filter_upwards [eventually_gt_atTop (0:ℝ),hl.eventually (gt_mem_nhds zero_lt_one)] with R hR hh
  rw [ice,power,← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_one]
  simpa [Real.rpow_two] using (le_of_lt hh)

end P23081.V3

