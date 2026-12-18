import BulkEstimate
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric TopologicalSpace
variable {u : ℕ → Vel d → ℝ} {M : ℝ}

def BallCauchy (u : ℕ → Vel d → ℝ) (s : ℕ → ℝ) :=
  ∀ k j : ℕ, CauchySeq (fun n => localMean (s k) (u n) (denseSeq (Vel d) j))

lemma mean_subsequence (h : ∀ n, SqInt (u n)) (hb : ∀ n, mass2 (u n) ≤ M) (s : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ BallCauchy (u ∘ φ) s := by
  let X := fun n (i : ℕ × ℕ) => localMean (s i.1) (u n) (denseSeq (Vel d) i.2)
  let T := fun i : ℕ × ℕ => √M * √(ballVol d (s i.1))
  have hi : ∀ n, X n ∈ {p : ℕ × ℕ → ℝ | ∀ i, p i ∈ Icc (-T i) (T i)} := by
    intro n i
    exact abs_le.mp (((h n).mean_bound _ _).trans (mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt (hb n)) (sqrt_nonneg _)))
  obtain ⟨p,_,φ,hφ,hp⟩ := (isCompact_pi_infinite (s:=fun i => Icc (-T i) (T i))
    (fun i => isCompact_Icc)).tendsto_subseq (x:=X) hi
  refine ⟨φ,hφ,?_⟩
  intro k j
  exact (tendsto_pi_nhds.mp hp (k,j)).cauchySeq

lemma BallCauchy.cover {s : ℕ → ℝ} (hh : BallCauchy u s) (hu : ∀ n, SqInt (u n))
    {k : ℕ} (hk : 0 < s k) (R : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i : ℕ × ℕ in atTop, ∀ x ∈ closedBall (0:Vel d) R,
      ∃ y, x ∈ ball y (s k) ∧
      |localMean (s k) (u i.1 - u i.2) y| ≤ ballVol d (s k) * √a / 2 := by
  let U := fun j : ℕ => ball (denseSeq (Vel d) j) (s k)
  have hc : closedBall (0:Vel d) R ⊆ ⋃ j, U j := by
    intro x _
    obtain ⟨j,hj⟩ := (denseRange_denseSeq (Vel d)).exists_dist_lt x hk
    exact mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨t,ht⟩ := (isCompact_closedBall _ _).elim_finite_subcover U (fun _ => isOpen_ball) hc
  have he : 0 < ballVol d (s k) * √a / 2 := by have h := ballVol_pos d hk; positivity
  have hi : ∀ᶠ i : ℕ × ℕ in atTop, ∀ j ∈ (t : Set ℕ),
      |localMean (s k) (u i.1 - u i.2) (denseSeq (Vel d) j)| ≤ ballVol d (s k) * √a / 2 := by
    rw [eventually_all_finite t.finite_toSet]
    intro j _
    filter_upwards [(cauchySeq_iff_tendsto_dist_atTop_0.mp (hh k j)).eventually
      (gt_mem_nhds he)] with i h
    rw [localMean_sub (hu _) (hu _),← Real.dist_eq]
    exact le_of_lt h
  filter_upwards [hi] with i hi'
  intro x hx
  obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨_,hx',hi' j hj⟩

end P23081.V3

