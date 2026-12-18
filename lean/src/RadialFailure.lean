import Threshold
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {K : Kernel} {ν q m L : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : ℝ → V}

theorem radialFailure (ha : AngularGrowth K ν) (hn : 0 ≤ ν) (hq : K.γ + ν < q)
    (hm : 0 < m) (hm' : m < 1) (hl : 1 < L) (hA : ContinuousOn A (Ioi 0))
    {c : ℝ} (hc : 0 < c) :
    ∃ p, RatioClass m L p ∧ Physical p ∧ Matches (profiles A) p ∧
      (∀ x y : R3, ‖x‖ = ‖y‖ → p x = p y) ∧
      D K (fun x => M x * p x) < c * E q p := by
  let n := Module.finrank ℝ (Tests V →ₗ[ℝ] ℝ) + 1
  have hp : 0 < (n:ℝ) := by unfold n; positivity
  obtain ⟨r,hr,hs,hb⟩ := distantShells ha hn hq n (div_pos (half_pos hc) hp)
  obtain ⟨a,hne,hphys,hf⟩ := zeroMoments hA hr (Nat.lt_succ_self _)
  apply Classical.byContradiction
  intro h
  apply (mixSmall hp hs hne hb).not_ge
  apply necessaryAlong hc (mixSmooth r a) (mixCompact r a)
  filter_upwards [(perturbClass hm hm' hl (mixSmooth r a) (mixCompact r a)).filter_mono
    nhdsWithin_le_nhds] with e he
  apply le_of_not_gt
  intro hg
  apply h
  refine ⟨perturb (mix r a) e,he,?_,?_,?_,hg⟩
  · intro b
    rw [scaledMoment,hphys (mode b) ⟨b,rfl⟩,mul_zero]
  · intro f hu
    rw [scaledMoment,hf f hu,mul_zero]
  · intro x y hxy
    simp only [perturb,mix,shell,hxy]
end P23081
