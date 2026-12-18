import MeanDraw
import NextSector
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

lemma mark_one_sector (s n : ℕ) (z : Sector (n+1)) :
    ordinaryMark (s+1) 0 ⟨n+1,z⟩ ≤
      ENNReal.ofReal (((s+1:ℕ):ℝ)/((n+1:ℕ):ℝ)) *
        markedSum (fun x => ENNReal.ofReal (gasWeight 0 x)) ⟨n+1,z⟩ := by
  have hh : markedSum (fun x => ENNReal.ofReal (gasWeight 0 x)) ⟨n+1,z⟩ =
      ENNReal.ofReal (particleSum (gasWeight 0) ⟨n+1,z⟩) :=
    (ENNReal.ofReal_sum_of_nonneg (fun i _ => zero_le_one.trans (weightOne 0 (z.1 i,z.2 i)))).symm
  rw [ordinaryMark,markedTuple,hh,← ENNReal.ofReal_mul (by positivity)]
  dsimp only
  rw [Nat.succ_descFactorial_succ,Nat.cast_mul]
  by_cases h : n.descFactorial s = 0
  · simp [h]
  have ha : (n.descFactorial s : ℝ) ≠ 0 := by exact_mod_cast h
  apply le_of_eq
  congr 1
  field_simp

lemma mean_sector (hd : 0 < δ) (Q : Measure R3) [IsProbabilityMeasure Q] (s n : ℕ) :
    (∫⁻ z, ordinaryMark (s+1) 0 z ∂sectorLaw δ Q (n+1)) ≤
    ENNReal.ofReal (nextCost δ n) *
      (ENNReal.ofReal ((s+1:ℕ):ℝ) * ∫⁻ x, ENNReal.ofReal (gasWeight 0 x) ∂maxwellLaw.prod Q) := by
  have hm := markedMeas (weightMeas 0).ennreal_ofReal
  have hstep : (∫⁻ z, ordinaryMark (s+1) 0 z ∂sectorLaw δ Q (n+1)) ≤
      ENNReal.ofReal (((s+1:ℕ):ℝ)/((n+1:ℕ):ℝ)) *
      ∫⁻ z, markedSum (fun x => ENNReal.ofReal (gasWeight 0 x)) z ∂sectorLaw δ Q (n+1) := by
    rw [← lintegral_const_mul _ hm,sectorLaw,lintegral_map (ordinary_mark_meas _ _) (sectorMeas _),
      lintegral_map (measurable_const.mul hm) (sectorMeas _)]
    exact lintegral_mono (mark_one_sector s n)
  refine (hstep.trans (mul_le_mul_of_nonneg_left
    (markedUpper (by positivity : 0 < (δ^2)⁻¹) δ Q (weightMeas 0).ennreal_ofReal n) (zero_le _))).trans ?_
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (next_nonneg hd n)]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  apply ENNReal.ofReal_le_ofReal
  convert mul_le_mul_of_nonneg_right (next_upper hd n) (Nat.cast_nonneg (s+1) : (0:ℝ) ≤ _) using 1
  ring

end P23081.V3

