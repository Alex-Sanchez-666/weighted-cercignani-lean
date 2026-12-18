import BranchBands
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {ρ η : ℝ} {j : Fin s}
open Metric

def grazingBand (η R : ℝ) (v : R3) : Set (R3 × R3) :=
  {p | p.2 ∈ closedBall (0:R3) R ∧ |inner ℝ (v-p.2) p.1| ≤ η}

theorem grazingBandMeas (η R : ℝ) (v : R3) : MeasurableSet (grazingBand η R v) :=
  (measurable_snd measurableSet_closedBall).inter (measurableSet_le
    (branchDotMeas (measurable_const.sub measurable_snd) measurable_fst).abs measurable_const)

theorem grazingSmall (η R : ℝ) (v : R3) :
    (surface.prod volume) (grazingBand η R v) ≤ bandCost R η * surface univ := by
  rw [Measure.prod_apply (grazingBandMeas _ _ _),← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [surfaceUnit] with n hn
  refine (measure_mono ?_).trans (slabVolume hn R (inner ℝ v n) η)
  intro w hw
  refine ⟨hw.1,?_⟩
  change |inner ℝ w n-inner ℝ v n| ≤ η
  rw [abs_sub_comm,← inner_sub_left]
  exact hw.2

def branchException (d η R : ℝ) (x : GasTuple s) (i : Fin s) :=
  grazingBand η R (x i).2 ∪ ⋃ j : Fin s,
    branchFailure d η R ((x i).1-(x j).1) (x i).2 (x j).2

theorem branchExceptionMeas (d η R : ℝ) (x : GasTuple s) (i : Fin s) :
    MeasurableSet (branchException d η R x i) :=
  (grazingBandMeas _ _ _).union (MeasurableSet.iUnion fun j => branchFailureMeas _ _ _ _ _ _)

theorem branchExceptionBound (hρ : 0 < ρ) (d η R : ℝ) (x : GasTuple s) (i : Fin s) :
    (surface.prod volume) (branchException d η R x i) ≤
      bandCost R η * surface univ + s * branchCost R η ρ := by
  refine (measure_union_le _ _).trans (add_le_add (grazingSmall _ _ _) ?_)
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ =>
    branchSmall hρ d η R ((x i).1-(x j).1) (x i).2 (x j).2).trans_eq ?_
  simp

theorem ClearPast.extend {R : ℝ} (hx : ClearPast d η t x) (hd : 0 < d) (hη : 0 < η)
    (hn : ‖n‖ = 1) (hp : x ∈ permitted ρ s) (hs : d*(4*R) < (ρ-2*d)*η)
    (hv : ∀ j, ‖(x j).2‖ ≤ R) (hw : ‖w‖ ≤ R)
    (he : (n,w) ∉ branchException d η R x i) :
    ClearPast d η t (attachParticle d x i w n) := by
  have hb : w ∈ closedBall (0:R3) R := by simpa using hw
  have hg : η ≤ |inner ℝ ((x i).2-w) n| := le_of_not_gt fun h => he (Or.inl ⟨hb,h.le⟩)
  have hf (j) : (n,w) ∉ branchFailure d η R ((x i).1-(x j).1) (x i).2 (x j).2 :=
    fun h => he (Or.inr (mem_iUnion.mpr ⟨j,h⟩))
  have hk : ‖backwardKick (x i).2 w n‖ ≤ 2*R := by
    unfold backwardKick
    split
    · rw [kick,norm_smul,Real.norm_eq_abs,hn,mul_one,two_mul]
      have hl := abs_real_inner_le_norm ((x i).2-w) n
      rw [hn,mul_one] at hl
      exact hl.trans ((norm_sub_le _ _).trans (add_le_add (hv i) hw))
    rw [norm_zero]; linarith [norm_nonneg w]
  have hh : d*(4*R) < (ρ-d-d)*η := by linarith
  apply hx.child hη hn hg
  · intro j hj
    refine pairFromLine hη ?_ ?_ hh ?_
    · change ρ-d ≤ ‖(x i).1-d • n-(x j).1‖
      rw [sub_right_comm]
      have ha := norm_sub_norm_le ((x i).1-(x j).1) (d • n)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd,hn,mul_one] at ha
      exact (sub_le_sub (hp i j hj.symm).le le_rfl).trans ha
    · simp only [addedState]
      exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add hw hk)) (hv j)).trans (by linarith))
    simp only [addedState]
    rw [sub_right_comm (x i).1]
    exact of_not_not fun h => hf j ⟨hb,Or.inl h⟩
  intro j hj
  by_cases ha : 0 < inner ℝ ((x i).2-w) n
  · refine pairFromLine hη ((sub_le_self ρ hd.le).trans (hp i j hj.symm).le) ?_ hh ?_
    · simp only [recoil]
      exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hv i) hk)) (hv j)).trans (by linarith))
    exact of_not_not fun h => hf j ⟨hb,Or.inr ⟨ha,h⟩⟩
  simpa [recoil,backwardKick,ha] using hx i j hj.symm
end P23081
