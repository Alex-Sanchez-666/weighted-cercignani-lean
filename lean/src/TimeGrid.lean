import TimeMesh
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

namespace TimeMesh
variable {a b x : ℝ} {n i j : ℕ}

def grid (a b : ℝ) (n : ℕ) (F : ℕ → ℝ≥0∞) (x : ℝ) :=
  ∑ i ∈ Finset.range (n+1), (span a b n i).indicator (fun _ => F i) x

lemma grid_meas (a b : ℝ) (n : ℕ) (F : ℕ → ℝ≥0∞) :
    Measurable (grid a b n F) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioc

lemma grid_at (h : a < b) (hi : i ∈ Finset.range (n+1))
    (hx : x ∈ span a b n i) (F : ℕ → ℝ≥0∞) : grid a b n F x = F i := by
  rw [grid,Finset.sum_eq_single_of_mem i hi,indicator_of_mem hx]
  intro j _ hj
  exact indicator_of_notMem (fun h' => Set.disjoint_left.mp (separate h n hj) h' hx) _

lemma grid_int (h : a < b) (n : ℕ) (F : ℕ → ℝ≥0∞) :
    (∫⁻ x in Ioc a b, grid a b n F x) =
      ∑ i ∈ Finset.range (n+1), F i * ENNReal.ofReal (tick a b n) := by
  unfold grid
  have hs (i : ℕ) : MeasurableSet (span a b n i) := measurableSet_Ioc
  have hm (i : ℕ) : Measurable ((span a b n i).indicator (fun _ => F i)) :=
    measurable_const.indicator (hs i)
  rw [lintegral_finset_sum _ (fun i _ => hm i)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [lintegral_indicator (hs i),Measure.restrict_restrict (hs i),
    inter_eq_left.mpr (inside h hi),setLIntegral_const,span,Real.volume_Ioc,step]

def speed (H : ℝ → ℝ) (a b : ℝ) (n i : ℕ) :=
  (H (edge a b n (i+1))-H (edge a b n i)) / tick a b n

end TimeMesh

end P23081.V3

