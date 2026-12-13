import ObservedLimit
import MainTheorem
open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace P23081

structure GasProfile (h : R3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  compact : HasCompactSupport h
  radial : ∀ x y, ‖x‖ = ‖y‖ → h x = h y
  support : Function.support h ⊆ {x | 1 < ‖x‖ ∧ ‖x‖ < 2}
  mass : (∫ x, M x * h x) = 0
  momentumZero : (∫ x, (M x * h x) • x) = 0
  kinetic : (∫ x, M x * h x * ‖x‖^2) = 0
  minus : (∫ x, M x * h x * speed x ^ (-1:ℝ)) = 1
  plus : (∫ x, M x * h x * speed x ^ (1:ℝ)) = 1

theorem gasProfileExists : ∃ h, GasProfile h := by
  obtain ⟨g,hg,hs,hi,hm⟩ := basicWitness 1 one_ne_zero (by norm_num)
  obtain ⟨ht,hu⟩ := liftSmooth g hg hs
  have hp (i : Fin 6) :
      (∫ x, M x * liftG g x * basic 1 (speed x) i) = vec 0 0 1 0 1 0 i := by
    have he := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i).integral_comp_comm hi
    rw [hm] at he
    have hz (x : ℝ) (hx : x ≤ 1) : g x * basic 1 x i = 0 := by
      have h : g x = 0 := by by_contra h; linarith [(hs h).1]
      rw [h,zero_mul]
    change (∫ x, g x * basic 1 x i ∂μM) = vec 0 0 1 0 1 0 i at he
    rw [← polar (fun x => g x * basic 1 x i) hz] at he
    simpa [liftG,mul_assoc] using he
  refine ⟨liftG g,ht,?_,?_,hu,?_,?_,?_,?_,?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall (0:R3) 2)
    intro x hx
    by_contra h
    exact hx (by rw [Metric.mem_closedBall,dist_zero_right]; exact (hu h).2.le)
  · intro x y he
    simp only [liftG,speed,he]
  · simpa [basic,vec] using hp 0
  · have he (x : R3) : density g 1 x - M x = M x * liftG g x := by unfold density; ring
    simpa only [he] using momentum g 1
  · simpa [basic,vec,speed] using hp 1
  · simpa [basic,vec,show (1:ℝ)-2 = -1 by norm_num] using hp 2
  · simpa [basic,vec] using hp 4

theorem GasProfile.informationPos {h : R3 → ℝ} (hp : GasProfile h) : 0 < energy 0 h := by
  have ht : ∃ x, h x ≠ 0 := by
    by_contra! hz
    have he := hp.plus
    simp [hz] at he
  obtain ⟨x,hx⟩ := ht
  have hi := energyIntCompact hp.smooth.continuous hp.compact 0
  simp only [energy,Real.rpow_zero,mul_one] at hi ⊢
  apply integral_pos_of_integrable_nonneg_nonzero _ hi _ (x := x)
  · exact mul_ne_zero (Mpos x).ne' (pow_ne_zero _ hx)
  · exact (show Continuous M by unfold M gaussian; fun_prop).mul (hp.smooth.continuous.pow 2)
  · exact fun y => mul_nonneg (Mpos y).le (sq_nonneg (h y))

theorem gasTesting {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ε δ : ι → ℝ} (he : Tendsto ε l (𝓝[>] 0)) (hd : Tendsto δ l (𝓝[>] 0))
    {h : R3 → ℝ} (hp : GasProfile h) :
    (∀ τ : ℝ, 0 ≤ τ → Tendsto (fun i => ε i / δ i) l (𝓝 τ) →
      Tendsto (fun i => observedError id h (ε i) (δ i)) l
        (𝓝 (normalCDF (-(τ*√(energy 0 h))/2)))) ∧
    (Tendsto (fun i => ε i / δ i) l atTop →
      Tendsto (fun i => observedError id h (ε i) (δ i)) l (𝓝 0)) :=
  testingLimits he hd hp.smooth hp.compact hp.mass hp.informationPos
    (fun _ => measurable_id) (fun _ => measurable_id) (Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl)
end P23081
