import StretchParameters
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g f : Vel d → ℝ} {a η ρ δ B A R C : ℝ}

lemma exp_moment_mono (a η : ℝ) (h : ∀ x, f x ≤ g x) :
    moment a η f ≤ moment a η g := by
  apply lintegral_mono
  intro x
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h x) (exp_pos _).le)

lemma exp_moment_add (a η : ℝ) (hf : Measurable f) (g : Vel d → ℝ) :
    moment a η (f+g) ≤ moment a η f + moment a η g := by
  unfold moment
  rw [← lintegral_add_left (by fun_prop : Measurable (fun v =>
    ENNReal.ofReal (exp (a * ‖v‖^η) * f v)))]
  apply lintegral_mono
  intro x
  dsimp only
  rw [Pi.add_apply,mul_add]
  exact ENNReal.ofReal_add_le

lemma exp_moment_scale (a η : ℝ) (hc : 0 ≤ C) (g : Vel d → ℝ) :
    moment a η (C • g) = ENNReal.ofReal C * moment a η g := by
  unfold moment
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ C,ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma integral_stretched (he : 0 < η) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vel d,
      (∫⁻ x, ENNReal.ofReal (stretched 1 η (x-u))) = ENNReal.ofReal C := by
  obtain ⟨_,hd⟩ := stretch_decay d (2+(d+1)) zero_lt_one he
  have hm := (stretch_cont (d:=d) 1 he).measurable
  have hp : ∀ v : Vel d, 0 < stretched 1 η v := fun _ => exp_pos _
  have hi := (hd.power_int hm (fun _ => (hp _).le)).1
  refine ⟨_,normalizer_positive hi hp,?_⟩
  intro u
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (hp x).le)]
  exact shifted_lint hm.ennreal_ofReal u

lemma HotSupply.translated {e K U : ℝ} {n : ℕ} (s : HotSupply g e n K U B η)
    (h : Room a η ρ δ B A) (ha : 0 < a) (he : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ} {u : Vel d}, ‖u‖ = R →
      moment a η (displaced g u) ≤ ENNReal.ofReal (C * exp (A*R^η)) := by
  obtain ⟨T,hT,ht⟩ := integral_stretched he d
  have hp := s.upos
  refine ⟨U*T,mul_pos hp hT,?_⟩
  intro R u hu
  rw [mul_right_comm U,ENNReal.ofReal_mul (by positivity : 0 ≤ U * exp (A*R^η)),
    ← ht u,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ U * exp (A*R^η)),displaced,
    s.formula,Pi.smul_apply,smul_eq_mul,stretched,stretched,mul_left_comm _ U,← mul_assoc U]
  have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h.shift ha he hu x)) hp.le
  rw [exp_add,exp_add] at hh
  simpa only [mul_assoc] using ENNReal.ofReal_le_ofReal hh

end P23081.V3

