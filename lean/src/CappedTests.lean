import RungCosts
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : ℝ → V}
    {p : R3 → ℝ} {L m : ℝ}

def radialTests (m L : ℝ) (A : ℝ → V) : Set (Density 3) :=
  {f | ∃ p, f = tiltM p ∧ RatioClass m L p ∧ Physical p ∧ Matches (profiles A) p ∧
       ∀ x y : R3, ‖x‖ = ‖y‖ → p x = p y}

def boundedRatios (m L : ℝ) (A : ℝ → V) : Set (Density 3) :=
  {f | ∃ p, f = tiltM p ∧ Capped L f ∧ (∀ᵐ x, m ≤ p x) ∧ Matches (profiles A) p}

lemma phys_test (hp : RatioClass m L p) (hm : Physical p) (a : Coeff) :
    Integrable (fun x => tiltM p x * mode a x) ∧
    (∫ x, tiltM p x * mode a x) = a.1 + a.2.2*(3:ℝ) := by
  have h0 : Integrable (fun x => maxwell x * mode a x) := M_finite.test a.1 a.2.1 a.2.2
  have hh : Integrable (fun x => tiltM p x * mode a x) := by
    apply (h0.norm.const_mul L).mono' 
      (((tiltM_meas hp.smooth.continuous.measurable).mul (modeCont a).measurable).aestronglyMeasurable)
    filter_upwards with x
    rw [tiltM,mul_right_comm,norm_mul,Real.norm_eq_abs (p _),abs_of_pos
      (hp.lower.trans_le (hp.bounds x).1),mul_comm]
    exact mul_le_mul_of_nonneg_right (hp.bounds x).2 (norm_nonneg _)
  refine ⟨hh,?_⟩
  have he : (∫ x, maxwell x * mode a x) = a.1+a.2.2*(3:ℝ) := by
    simpa using (M_normal (d:=3)).evaluate a.1 a.2.1 a.2.2
  rw [← he,← sub_eq_zero,← integral_sub hh h0,← hm a]
  apply integral_congr_ae; filter_upwards with x
  simp only [tiltM,standard3]; ring

lemma tests_in_ratios : radialTests m L A ⊆ boundedRatios m L A := by
  rintro f ⟨p,rfl,hp,hv,ha,_⟩
  have h₀ := phys_test hp hv (1,0,0)
  have h₂ := phys_test hp hv (0,0,1)
  simp only [mode,zero_add,zero_mul,inner_zero_left,add_zero,mul_one,one_mul] at h₀ h₂
  refine ⟨p,rfl,⟨⟨tiltM_meas hp.smooth.continuous.measurable,h₀.1,h₀.2,?_,?_,?_⟩,?_,?_⟩,
    Eventually.of_forall (fun x => (hp.bounds x).1),ha⟩
  · intro b
    have h := (phys_test hp hv (0,b,0)).2
    simpa only [mode,zero_add,add_zero,zero_mul,mul_comm] using h
  · simpa only [mul_comm] using h₂.1
  · simpa only [Nat.cast_ofNat,mul_comm] using h₂.2
  · intro x; exact (mul_pos (maxwell_pos _) (hp.lower.trans_le (hp.bounds x).1)).le
  filter_upwards with x
  rw [tiltM,mul_comm]
  exact mul_le_mul_of_nonneg_right (hp.bounds x).2 (maxwell_pos _).le

end P23081.V3

