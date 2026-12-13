import InitialShift
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
noncomputable def cloudObstacle (d : ℝ) (z : R3) : Set Cloud :=
  {c | c.2.1 ∈ hit d d z c.1}

theorem cloudObstacleMeas (d : ℝ) (z : R3) : MeasurableSet (cloudObstacle d z) := by
  rw [Sigma.instMeasurableSpace,MeasurableSpace.measurableSet_iInf]
  intro n
  exact measurable_fst (hitMeas d d z n)

theorem obstacleChance (hd : 0 < d) (Q : Measure R3) [IsProbabilityMeasure Q] (z : R3) :
    (initialLaw d Q).real (cloudObstacle d z) ≤ excludedCoeff*d := by
  let a := (d^2)⁻¹
  let P := fun n => ((hardCenters a d n).prod (sample Q n)).map (Sigma.mk n : Sector n → Cloud)
  have he (n) : (P n (cloudObstacle d z)).toReal = sectorHit a d z n := by
    have hh : (Sigma.mk n : Sector n → Cloud) ⁻¹' cloudObstacle d z =
        hit d d z n ×ˢ (univ : Set (Fin n → R3)) := by
      ext p
      simp [cloudObstacle]
    unfold P
    rw [Measure.map_apply (sectorMeas n) (cloudObstacleMeas d z),hh,Measure.prod_prod,
      show sample Q n univ = 1 from measure_univ,mul_one,hardCenters,Measure.smul_apply,
      Measure.restrict_apply (hitMeas d d z n),inter_eq_self_of_subset_left
        (show hit d d z n ⊆ allowed d n from fun _ h => h.1),
      freeCenters,Measure.smul_apply,smul_eq_mul,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_mul,ENNReal.toReal_inv]
    unfold sectorHit poissonProb hitProb Measure.real
    ring
  have hm : (initialLaw d Q).real (cloudObstacle d z) = ∑' n, sectorHit a d z n := by
    have hf := measure_ne_top (initialLaw d Q) (cloudObstacle d z)
    rw [initialLaw,ensemble,Measure.sum_apply _ (cloudObstacleMeas d z)] at hf
    rw [Measure.real,initialLaw,ensemble,Measure.sum_apply _ (cloudObstacleMeas d z),
      ENNReal.tsum_toReal_eq (fun n => ne_top_of_le_ne_top hf (ENNReal.le_tsum n))]
    exact tsum_congr he
  rw [hm]
  have hh := (scaledInsertion hd z).1
  unfold insertionChance at hh
  unfold a
  linarith

def obstacleSet (d : ℝ) (x : GasTuple s) := ⋃ i, cloudObstacle d (x i).1

theorem obstacleMeas (d : ℝ) (x : GasTuple s) : MeasurableSet (obstacleSet d x) :=
  MeasurableSet.iUnion fun i => cloudObstacleMeas d (x i).1

theorem obstacleBound (hd : 0 < d) (Q : Measure R3) [IsProbabilityMeasure Q] (x : GasTuple s) :
    (initialLaw d Q).real (obstacleSet d x) ≤ s*excludedCoeff*d := by
  refine le_trans (measureReal_iUnion_fintype_le (fun i => cloudObstacle d (x i).1)) ?_
  refine (Finset.sum_le_sum (fun i _ => obstacleChance hd Q (x i).1)).trans_eq ?_
  simp [mul_assoc]
end P23081
