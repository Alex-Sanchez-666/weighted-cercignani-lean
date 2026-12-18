import GapIteration
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}
variable {η ρ R K D H : ℝ} {S : Set (R3 × R3)}
variable {N k : ℕ}
open Metric

def pairRisk (d η R : ℝ) (z : GasState) : Set GasState :=
  (closedBall (0:R3) (2*R) ×ˢ closedBall z.2 η) ∪
  {p | p.1 ∈ closedBall (0:R3) (2*R) ∧ p.2 ∈ closedBall (0:R3) R ∧
    ¬ OffLine (2*d) (p.2-z.2) (p.1-z.1)}

theorem pairRiskMeas {α : Type*} [MeasurableSpace α] {p z : α → GasState}
    (hp : Measurable p) (hz : Measurable z) (d η R : ℝ) :
    MeasurableSet {x | p x ∈ pairRisk d η R (z x)} := by
  have hs : MeasurableSet {x | (p x).2 ∈ closedBall (z x).2 η} :=
    measurableSet_le (hp.snd.dist hz.snd) measurable_const
  exact ((hp.fst measurableSet_closedBall).inter hs).union
    ((hp.fst measurableSet_closedBall).inter ((hp.snd measurableSet_closedBall).inter
      (offLineMeas (hp.snd.sub hz.snd) (hp.fst.sub hz.fst) (2*d)).compl))

noncomputable def riskVolume (d η R : ℝ) :=
  volume (closedBall (0:R3) (2*R))*volume (closedBall (0:R3) η) +
    bandCost (2*R) (2*d)*volume (closedBall (0:R3) R)

theorem riskVolumeFinite (d η R : ℝ) : riskVolume d η R ≠ ⊤ := by
  unfold riskVolume bandCost
  simp only [EuclideanSpace.volume_closedBall_fin_three]
  finiteness

theorem pairRiskVolume (d η R : ℝ) (z : GasState) :
    volume (pairRisk d η R z) ≤ riskVolume d η R := by
  let S := {p : GasState | p.1 ∈ closedBall (0:R3) (2*R) ∧ p.2 ∈ closedBall (0:R3) R ∧
    ¬ OffLine (2*d) (p.2-z.2) (p.1-z.1)}
  have hm : MeasurableSet S :=
    (measurable_fst measurableSet_closedBall).inter ((measurable_snd measurableSet_closedBall).inter
      (offLineMeas (measurable_snd.sub measurable_const) (measurable_fst.sub measurable_const) (2*d)).compl)
  unfold riskVolume pairRisk
  rw [Measure.volume_eq_prod]
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · rw [Measure.prod_prod,EuclideanSpace.volume_closedBall_fin_three z.2,
      EuclideanSpace.volume_closedBall_fin_three (0:R3) η]
  rw [Measure.prod_apply_symm hm,← setLIntegral_const,← lintegral_indicator measurableSet_closedBall]
  apply lintegral_mono
  intro v
  by_cases hv : v ∈ closedBall (0:R3) R
  · rw [indicator_of_mem hv]
    obtain ⟨e,he,hh,_⟩ := planeAxis (v-z.2) 0
    refine (measure_mono ?_).trans (slabVolume he (2*R) (inner ℝ z.1 e) (2*d))
    intro p hp
    refine ⟨hp.1,?_⟩
    have hl := lineProjection he hh hp.2.2
    rw [inner_sub_left] at hl
    exact hl.le
  have hh : (fun p : R3 => (p,v)) ⁻¹' S = ∅ :=
    eq_empty_of_forall_notMem fun _ h => hv h.2.1
  change volume ((fun p : R3 => (p,v)) ⁻¹' S) ≤ _
  rw [hh,measure_empty]
  exact zero_le _
end P23081
