import ProjectionAxis
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {ρ η : ℝ} {j : Fin s}
open Metric

def branchFailure (d η R : ℝ) (q v z : R3) : Set (R3 × R3) :=
  {p | p.2 ∈ closedBall (0:R3) R ∧
    (¬ OffLine η (q-d • p.1) (p.2+backwardKick v p.2 p.1-z) ∨
     0 < inner ℝ (v-p.2) p.1 ∧ ¬ OffLine η q (v-backwardKick v p.2 p.1-z))}

theorem offLineMeas {α : Type*} [MeasurableSpace α] {q u : α → R3}
    (hq : Measurable q) (hu : Measurable u) (η : ℝ) :
    MeasurableSet {a | OffLine η (q a) (u a)} :=
  (hq.prodMk hu) (offLineClosed continuous_fst continuous_snd η).measurableSet

theorem branchFailureMeas (d η R : ℝ) (q v z : R3) :
    MeasurableSet (branchFailure d η R q v z) := by
  have hm : Measurable (fun p : R3 × R3 => inner ℝ (v-p.2) p.1) :=
    branchDotMeas (measurable_const.sub measurable_snd) measurable_fst
  have hk : Measurable (fun p : R3 × R3 => backwardKick v p.2 p.1) :=
    Measurable.ite (measurableSet_lt measurable_const hm) (hm.smul measurable_fst) measurable_const
  exact (measurable_snd measurableSet_closedBall).inter
    ((offLineMeas (measurable_const.sub (measurable_fst.const_smul d))
      ((measurable_snd.add hk).sub measurable_const) η).compl.union
      ((measurableSet_lt measurable_const hm).inter (offLineMeas measurable_const
        ((measurable_const.sub hk).sub measurable_const) η).compl))

noncomputable def bandCost (R η : ℝ) :=
  ENNReal.ofReal (2*η) * volume (closedBall (0:R3) (R+1))

theorem branchSection {e q : R3} (he : ‖e‖ = 1) (hq : inner ℝ q e = 0)
    (hρ : 0 < ρ) (hn : ‖n‖ = 1) (h : ρ ≤ |inner ℝ n e|)
    (d η R : ℝ) (v z : R3) :
    volume (Prod.mk n ⁻¹' branchFailure d η R q v z) ≤ bandCost R η + bandCost R (η/ρ) := by
  obtain ⟨a,ha,haq,han⟩ := planeAxis q n
  let c := inner ℝ v n - inner ℝ (v-z) e / inner ℝ n e
  have hh : Prod.mk n ⁻¹' branchFailure d η R q v z ⊆
      ballBand R a (inner ℝ z a) η ∪ ballBand R n c (η/ρ) := by
    rintro w ⟨hw,hw'|⟨hg,hl⟩⟩
    · exact Or.inl ⟨hw,addedProjection ha haq han hw'⟩
    exact Or.inr ⟨hw,recoilProjection he hq hρ h hg hl⟩
  exact (measure_mono hh).trans ((measure_union_le _ _).trans
    (add_le_add (slabVolume ha _ _ _) (slabVolume hn _ _ _)))

noncomputable def branchCost (R η ρ : ℝ) :=
  (bandCost R η + bandCost R (η/ρ)) * surface univ +
    volume (closedBall (0:R3) R) * bandCost 2 (2*ρ)

theorem branchSmall (hρ : 0 < ρ) (d η R : ℝ) (q v z : R3) :
    (surface.prod volume) (branchFailure d η R q v z) ≤ branchCost R η ρ := by
  obtain ⟨e,he,hq,_⟩ := planeAxis q 0
  let S := narrowBand e 0 ρ
  let C := volume (closedBall (0:R3) R)
  let K := bandCost R η + bandCost R (η/ρ)
  have hm := narrowMeas e 0 ρ
  rw [Measure.prod_apply (branchFailureMeas _ _ _ _ _ _)]
  have hh : (∫⁻ n, volume (Prod.mk n ⁻¹' branchFailure d η R q v z) ∂surface) ≤
      ∫⁻ n, K + S.indicator (fun _ => C) n ∂surface := by
    apply lintegral_mono_ae
    filter_upwards [surfaceUnit] with n hn
    by_cases hs : n ∈ S
    · rw [indicator_of_mem hs]
      exact (measure_mono (show Prod.mk n ⁻¹' branchFailure d η R q v z ⊆ closedBall (0:R3) R
        from fun _ h => h.1)).trans le_add_self
    have hl : ρ ≤ |inner ℝ n e| := by simp [S,narrowBand] at hs; exact hs.le
    exact (branchSection he hq hρ hn hl d η R v z).trans le_self_add
  refine hh.trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,lintegral_indicator hm,setLIntegral_const]
  have hu : surface S ≤ bandCost 2 (2*ρ) := by
    unfold bandCost
    rw [show (2:ℝ)+1 = 3 by norm_num,show 2*(2*ρ) = 4*ρ by ring]
    exact surfaceBand he ρ
  exact add_le_add le_rfl (mul_le_mul_left' hu _)
end P23081
