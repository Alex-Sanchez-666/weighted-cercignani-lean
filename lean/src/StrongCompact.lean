import QuadraticCauchy
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def Strong2 {E : Type*} [MeasureSpace E] (u : ℕ → E → ℝ) (v : E → ℝ) :=
  Tendsto (fun n => mass2 (u n-v)) atTop (𝓝 0)

variable {u : ℕ → Vel d → ℝ} {M : ℝ}

theorem compact_square (hu : ∀ n, SqInt (u n)) (hb : ∀ n, mass2 (u n) ≤ M)
    (ht : Tight2 u) (hh : TranslateSmall u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Vel d → ℝ, SqInt v ∧ Strong2 (u ∘ φ) v := by
  obtain ⟨s,hs⟩ := hh.mesh hu
  obtain ⟨φ,hφ,hc⟩ := mean_subsequence hu hb s
  have hm := (hs.subseq hφ).cauchy (fun n => hu (φ n)) (ht.subseq hφ) hc
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hm
  have hi := SqInt.of_mem (Lp.stronglyMeasurable v).measurable (Lp.memLp v)
  have he : hi.vec = v := by
    apply Lp.ext
    exact hi.mem.coeFn_toLp
  refine ⟨φ,hφ,v,hi,?_⟩
  have ht' : Tendsto (fun n => dist (hu (φ n)).vec v) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hv
  rw [← he] at ht'
  simpa only [fun n => (hu (φ n)).dist_sq hi,zero_pow (by norm_num : 2 ≠ 0)] using ht'.pow 2

end P23081.V3

