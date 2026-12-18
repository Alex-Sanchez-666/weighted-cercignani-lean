import CappedTests
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A : ℝ → V} {m L R : ℝ}

def rungNumber (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Module.finrank ℝ (Tests V →ₗ[ℝ] ℝ) + 1

lemma radial_witness (ha : ContinuousOn A (Ioi 0)) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
    (hr : 1 ≤ R) :
    let n := rungNumber V
    let s := rungs R n
    ∃ (a : Fin n → ℝ) (t : ℝ), a ≠ 0 ∧ 0 < t ∧
      (∀ v, shiftRatio (mix s a) t v ∈ Icc (1/2:ℝ) 2) ∧
      tiltM (shiftRatio (mix s a) t) ∈ radialTests m L A := by
  let n := rungNumber V
  let s := rungs R n
  obtain ⟨a,hne,hv,hf⟩ := zeroMoments ha (r:=s) (rungs_one hr) (Nat.lt_succ_self _)
  have h1 := perturbClass hm hm' hl (mixSmooth s a) (mixCompact s a)
  have h2 := perturbClass (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (by norm_num : (1:ℝ)<2) (mixSmooth s a) (mixCompact s a)
  obtain ⟨t,ht,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    ((h1.and h2).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))).exists
  refine ⟨a,t,hne,ht,h₂.bounds,P23081.perturb (mix s a) t,rfl,h₁,?_,?_,?_⟩
  · intro b
    rw [scaledMoment,hv (mode b) ⟨b,rfl⟩,mul_zero]
  · intro f hu
    rw [scaledMoment,hf f hu,mul_zero]
  intro x y hxy
  simp only [P23081.perturb,mix,shell,hxy]

end P23081.V3

