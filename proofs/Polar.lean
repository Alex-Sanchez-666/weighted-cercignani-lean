import Velocity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
open MeasureTheory Set Real Filter Topology
namespace P23081
noncomputable def gaussian (r : ℝ) := √(2/π)/(4*π)*exp (-(r^2/2))
noncomputable def M (u : R3) := gaussian ‖u‖

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem polar (f : ℝ → E) (hf : ∀ x ≤ 1, f x = 0) :
    (∫ u : R3, M u • f (speed u)) = ∫ x, f x ∂μM := by
  have hr : Continuous ρ := by unfold ρ; fun_prop
  unfold μM
  rw [integral_withDensity_eq_integral_toReal_smul hr.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  have hh (x : ℝ) : (ENNReal.ofReal (ρ x)).toReal = ρ x :=
    ENNReal.toReal_ofReal (by unfold ρ; positivity)
  simp_rw [hh]
  rw [← integral_add_left_eq_self (fun x => ρ x • f x) (1:ℝ)]
  change (∫ u : R3, (fun r => gaussian r • f (1+r)) ‖u‖) = _
  rw [integral_fun_norm_addHaar (volume : Measure R3) (fun r => gaussian r • f (1+r)), ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioi (0:ℝ)) (f := fun x => ρ (1+x) • f (1+x)) (by
      intro x hx
      simp only [mem_Ioi,not_lt] at hx
      dsimp
      rw [hf _ (by linarith),smul_zero])]
  have hb : (volume : Measure R3).real (Metric.ball 0 1) = π*4/3 := by
    rw [Measure.real,EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  rw [hb,← Nat.cast_smul_eq_nsmul ℝ,← integral_smul,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  simp only [R3,finrank_euclideanSpace_fin, Nat.reduceSub, gaussian,ρ,add_sub_cancel_left,
    ← mul_smul]
  norm_num
  congr 1
  field_simp

noncomputable def density (g : ℝ → ℝ) (ε : ℝ) (u : R3) :=
  M u * (1 + ε * liftG g u)

noncomputable def entropy3 (g : ℝ → ℝ) (q ε : ℝ) :=
  ∫ u : R3, speed u ^ q * density g ε u * log (density g ε u / M u)

theorem Mpos (u : R3) : 0 < M u := by unfold M gaussian; positivity

theorem entropy_polar (g : ℝ → ℝ) (hs : Function.support g ⊆ Ioo (2:ℝ) 3) (q ε : ℝ) :
    entropy3 g q ε = W μM g q ε := by
  unfold W entropy3
  rw [← polar (fun x => x^q * cost (ε*g x)) (by
    intro x hx
    have hz : g x = 0 := by
      by_contra hn
      linarith [(hs hn).1]
    simp [hz,cost])]
  apply integral_congr_ae
  filter_upwards with u
  simp only [density,liftG,cost,smul_eq_mul,mul_div_cancel_left₀ _ (Mpos u).ne']
  ring

theorem momentum (g : ℝ → ℝ) (ε : ℝ) :
    (∫ u : R3, (density g ε u - M u) • u) = 0 := by
  let F := fun u : R3 => (density g ε u - M u) • u
  have ho : (fun u => F (-u)) = fun u => -F u := by
    ext u
    simp [F,density,M,liftG,speed]
  have h := integral_neg_eq_self F volume
  rw [ho,integral_neg] at h
  have hz : (2:ℝ) • (∫ u, F u) = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact h
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem moment_polar (k ε : ℝ) (g : ℝ → ℝ) (hs : Function.support g ⊆ Ioo (2:ℝ) 3) :
    (∫ u : R3, (density g ε u - M u) • v k (speed u)) =
    ε • (∫ x, g x • v k x ∂μM) := by
  rw [← polar (fun x => g x • v k x) (by
    intro x hx
    have hz : g x = 0 := by
      by_contra hn
      linarith [(hs hn).1]
    simp [hz]), ← integral_smul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [density,liftG,← mul_smul]
  congr 1
  ring
end P23081
