import SpreadProfile
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def algebraic (N : ℕ) (x : Vel d) := ((1+‖x‖)^N)⁻¹

lemma algebraic_pos (N : ℕ) (x : Vel d) : 0 < algebraic N x := by
  unfold algebraic; positivity

lemma algebraic_one (N : ℕ) (x : Vel d) : algebraic N x ≤ 1 := by
  unfold algebraic
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

@[fun_prop] lemma algebraic_cont (N : ℕ) : Continuous (algebraic N (d:=d)) := by
  unfold algebraic; apply Continuous.inv₀ (by fun_prop); intro x; positivity

lemma algebraic_int {N : ℕ} (hn : d < N) :
    Integrable (algebraic (d:=d) N) := by
  have hi := integrable_one_add_norm (μ:=(volume : Measure (Vel d)))
    (show (Module.finrank ℝ (Vel d):ℝ) < (N:ℝ) by simpa using hn)
  simpa only [algebraic,show ∀ x : Vel d, (1+‖x‖)^(-(N:ℝ)) = ((1+‖x‖)^(N:ℝ))⁻¹ from fun _ => Real.rpow_neg (by positivity) _,
    Real.rpow_natCast] using hi

def pillow (x : Vel d) := dens (algebraic (d+1)) x
def pillowMass (d : ℕ) := ∫⁻ x : Vel d, pillow x
def spurMass (d : ℕ) (γ : ℝ) := ∫⁻ x : Vel d, ENNReal.ofReal (spur γ ‖x‖)

@[fun_prop] lemma pillow_meas : Measurable (pillow (d:=d)) :=
  dens_meas (algebraic_cont _).measurable

lemma pillow_one (x : Vel d) : pillow x ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (algebraic_one _ _)

lemma pillowMass_fin (d : ℕ) : pillowMass d ≠ ⊤ := by
  unfold pillowMass pillow dens
  rw [← ofReal_integral_eq_lintegral_ofReal (algebraic_int (Nat.lt_succ_self d))
    (Eventually.of_forall fun x => (algebraic_pos _ x).le)]
  exact ENNReal.ofReal_ne_top

lemma spurMass_fin [NeZero d] {γ : ℝ} (hg : -(d:ℝ) < γ) : spurMass d γ ≠ ⊤ := by
  have hi := (gaussian_moment hg (by norm_num : (0:ℝ)<1)).const_mul (exp 1)
  unfold spurMass spur
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => by dsimp only; positivity)]
  exact ENNReal.ofReal_ne_top

lemma shifted_lint {G : Vel d → ℝ≥0∞} (hG : Measurable G) (u : Vel d) :
    (∫⁻ x, G (x-u)) = ∫⁻ x, G x := by
  simp only [sub_eq_add_neg]
  exact (measurePreserving_add_right volume (-u)).lintegral_comp hG

end P23081.V3

