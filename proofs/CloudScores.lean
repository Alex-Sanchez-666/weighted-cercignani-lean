import FreeCloud
open MeasureTheory Real Set
namespace P23081
noncomputable def initialCloud (h : R3 → ℝ) (e : ℝ) (x v : R3) :=
  freeCloud 0 x v * perturb h e v
noncomputable def slowScore (v : R3) := (speed v)⁻¹
noncomputable def fastScore (v : R3) := min (speed v) 3
noncomputable def signal (f : R3 → R3 → ℝ) (t : ℝ) (a : R3 → ℝ) :=
  ∫ z : GasState, a z.2 * (f z.1 z.2 - freeCloud t z.1 z.2)

theorem scoreBounds (v : R3) : slowScore v ∈ Icc (0:ℝ) 1 ∧ fastScore v ∈ Icc (1:ℝ) 3 :=
  ⟨⟨(inv_pos.mpr (speed_pos v)).le,inv_le_one_of_one_le₀ (speed_one v)⟩,
    ⟨le_min (speed_one v) (by norm_num),min_le_right _ _⟩⟩

theorem initialDelta (h : R3 → ℝ) (e : ℝ) (x v : R3) :
    initialCloud h e x v - freeCloud 0 x v = (M x * e) * (M v * h v) := by
  simp only [initialCloud,freeCloud,perturb,zero_smul,sub_zero]
  ring

theorem localMatch {h : R3 → ℝ} (hp : GasProfile h) (e : ℝ) (x : R3) :
    (∫ v, initialCloud h e x v - freeCloud 0 x v) = 0 ∧
    (∫ v, (initialCloud h e x v - freeCloud 0 x v) • v) = 0 ∧
    (∫ v, (initialCloud h e x v - freeCloud 0 x v)*‖v‖^2) = 0 := by
  simp_rw [initialDelta]
  constructor
  · rw [integral_const_mul,hp.mass,mul_zero]
  constructor
  · simp_rw [mul_smul]
    rw [integral_smul]
    have hm := hp.momentumZero
    simp_rw [mul_smul] at hm
    rw [integral_smul,hm,smul_zero,smul_zero]
  simp_rw [mul_assoc]
  have hk := hp.kinetic
  simp_rw [mul_assoc] at hk
  rw [integral_const_mul,integral_const_mul,hk,mul_zero,mul_zero]

theorem initialSignal {h a : R3 → ℝ} (e : ℝ) (ha : (∫ v, M v*h v*a v) = 1) :
    signal (initialCloud h e) 0 a = e := by
  unfold signal
  have he (z : GasState) : a z.2 * (initialCloud h e z.1 z.2 - freeCloud 0 z.1 z.2) =
      (M z.1*e) * (M z.2*h z.2*a z.2) := by rw [initialDelta]; ring
  simp_rw [he]
  change (∫ z, (M z.1*e)*(M z.2*h z.2*a z.2) ∂(volume : Measure R3).prod (volume : Measure R3)) = _
  rw [integral_prod_mul (fun x => M x*e) (fun v => M v*h v*a v),ha,integral_mul_const,maxwellMass]
  ring

theorem scoreMoments {h : R3 → ℝ} (hp : GasProfile h) :
    (∫ v, M v*h v*slowScore v) = 1 ∧ (∫ v, M v*h v*fastScore v) = 1 := by
  constructor
  · simpa [slowScore,Real.rpow_neg_one] using hp.minus
  refine Eq.trans ?_ hp.plus
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : h v = 0
  · simp [hv]
  have ht : speed v ≤ 3 := by unfold speed; linarith [(hp.support hv).2]
  simp [fastScore,min_eq_left ht]

theorem initialScores {h : R3 → ℝ} (hp : GasProfile h) (e : ℝ) :
    signal (initialCloud h e) 0 slowScore = e ∧ signal (initialCloud h e) 0 fastScore = e :=
  ⟨initialSignal e (scoreMoments hp).1,initialSignal e (scoreMoments hp).2⟩
end P23081
