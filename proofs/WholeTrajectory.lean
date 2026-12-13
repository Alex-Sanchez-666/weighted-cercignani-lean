import PhysicalTesting
open MeasureTheory Real Set Filter Topology
namespace P23081

noncomputable def movie (d : ℝ) (y : Snapshot) (t : Ici (0:ℝ)) :=
  snapshotFlow d t.val y

theorem movieMeas {d : ℝ} (hd : 0 < d) : Measurable (movie d) :=
  measurable_pi_lambda _ (fun t => snapshotFlowMeas hd t.val)

theorem movieStart (d : ℝ) (y : Snapshot) :
    movie d y ⟨0,by simp⟩ = y := by
  unfold movie snapshotFlow liftSnapshot
  split
  · next h => change forgetLabels (evolve d (Classical.choose h) 0) = y; rw [evolveZero]; exact Classical.choose_spec h
  rfl

theorem movieError {m L d t e : ℝ} {h : R3 → ℝ}
    (hd : 0 < d) (ht : 0 ≤ t) (hp : GasProfile h) (hc : RatioClass m L (perturb h e)) :
    observedError (movie d) h e d = observedError (snapshotFlow d t) h e d := by
  have hm : (∫ x, M x*(perturb h e x-1)) = 0 := by
    simp_rw [show ∀ x, M x * (perturb h e x-1) = e * (M x * h x) by intro x; unfold perturb; ring]
    rw [integral_const_mul,hp.mass,mul_zero]
  have he := recoveredSnapshot hc hm (movieMeas hd)
    (show Measurable (fun z : Ici (0:ℝ) → Snapshot => z ⟨0,by simp⟩) by fun_prop)
    (d := d) (Eventually.of_forall (movieStart d))
  exact he.trans (recoveredSnapshot hc hm (snapshotFlowMeas hd t) (snapshotBackMeas hd t)
    (snapshotRecovered hd ht)).symm

theorem trajectoryTesting {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ε δ : ι → ℝ} (he : Tendsto ε l (𝓝[>] 0)) (hd : Tendsto δ l (𝓝[>] 0))
    (hpδ : ∀ i, 0 < δ i) {h : R3 → ℝ} (hp : GasProfile h) :
    (∀ τ : ℝ, 0 ≤ τ → Tendsto (fun i => ε i / δ i) l (𝓝 τ) →
      Tendsto (fun i => observedError (movie (δ i)) h (ε i) (δ i)) l
        (𝓝 (normalCDF (-(τ*√(energy 0 h))/2)))) ∧
    (Tendsto (fun i => ε i / δ i) l atTop →
      Tendsto (fun i => observedError (movie (δ i)) h (ε i) (δ i)) l (𝓝 0)) :=
  testingLimits he hd hp.smooth hp.compact hp.mass hp.informationPos
    (fun i => movieMeas (hpδ i))
    (g := fun _ (z : Ici (0:ℝ) → Snapshot) => z ⟨0,by simp⟩)
    (fun _ => by fun_prop) (Eventually.of_forall fun i => Eventually.of_forall (movieStart (δ i)))

theorem movieSmall {h : R3 → ℝ} (hp : GasProfile h) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ d : ℝ, 0 < d → ∀ t : ℝ, 0 ≤ t →
      observedError (movie d) h e d = observedError (snapshotFlow d t) h e d := by
  filter_upwards [perturbClass (by norm_num : (0:ℝ)<1/2) (by norm_num)
    (by norm_num : (1:ℝ)<2) hp.smooth hp.compact] with e he d hd t ht
  exact movieError hd ht hp he
end P23081
