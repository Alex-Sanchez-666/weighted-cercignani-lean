import ProjectEnergy
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

open scoped ContDiff

theorem paperProjection {K : Kernel} {ν : ℝ} (hk : PaperRegime K ν) :
    let k := K.γ+ν
    ∃ c : ℝ, 0 < c ∧ ∀ g : R3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∃! p, Projects g p) ∧ ∀ p, Projects g p →
      c*(∫ x, M x * bracket x^k * (g x-mode p x)^2) ≤ sphereQ K g := by
  let k := K.γ+ν
  obtain ⟨c,hc,hs⟩ := hk.coercive
  obtain ⟨D,hD,hd⟩ := projectEnergy k
  refine ⟨c/((2:ℝ)^|k| *D),by positivity,?_⟩
  intro g hg hgc
  obtain ⟨q,hq⟩ := hs g hg hgc
  refine ⟨orthogonalMode hg.continuous hgc,?_⟩
  intro p hp
  rw [sphereQEq K hg.continuous.measurable]
  refine le_trans ?_ hq
  have ht := (bracketResidual hg.continuous hgc k p).trans
    (mul_le_mul_of_nonneg_left (hd g hg.continuous hgc p hp q) (by positivity))
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ c/((2:ℝ)^|k| *D))).trans_eq ?_
  change _ = c*energy k (fun x => g x-mode q x)
  field_simp
end P23081
