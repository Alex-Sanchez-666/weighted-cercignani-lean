import PackDraw
import DrawSymmetry
import DrawSampler
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

lemma label_pool {P : Measure Cloud} (i : Fin s) {g : SamplerProfile}
    (he : g.law = (ordinaryLaw P s).map (eval i)) :
    Pooling ((ordinaryLaw P s).map (packSector s)) g.law (s:ℝ) := by
  let U := ordinaryLaw P s
  have hs : 0 < s := Fin.pos i
  refine ⟨by exact_mod_cast hs,?_⟩
  intro a ha hi
  have hl (j : Fin s) : U.map (eval j) = g.law := (same_label P j i).trans he.symm
  have hj (j : Fin s) : Integrable (fun x => a (x j)) U := by
    rw [← hl j] at hi
    exact (integrable_map_measure ha.aestronglyMeasurable (measurable_pi_apply j).aemeasurable).mp hi
  have hm := (particleSumMeas ha).aestronglyMeasurable (μ := U.map (packSector s))
  have hx (j : Fin s) : (∫ x, a (x j) ∂U) = ∫ z, a z ∂g.law := by
    rw [← hl j,integral_map (measurable_pi_apply j).aemeasurable ha.aestronglyMeasurable]
  have hs1 : particleSum a ∘ packSector s = fun x => ∑ j, a (x j) := rfl
  constructor
  · rw [integrable_map_measure hm (packSectorMeas s).aemeasurable]
    rw [hs1]
    exact integrable_finset_sum (f := fun j (x : GasTuple s) => a (x j)) Finset.univ fun j _ => hj j
  rw [integral_map (packSectorMeas s).aemeasurable hm]
  have hs2 : (fun x => particleSum a (packSector s x)) = fun x => ∑ j, a (x j) := hs1
  rw [hs2,integral_finset_sum (f := fun j (x : GasTuple s) => a (x j)) Finset.univ (fun j _ => hj j)]
  simp [hx]

end P23081.V3

