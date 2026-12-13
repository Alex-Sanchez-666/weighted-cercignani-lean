import ScaleVolume
import IndependentScale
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
variable {z : ℝ}

noncomputable def scaleCoeff := 48*sphereFactor*surface.real univ + 108*sphereFactor^2

theorem scaleCost (hz : z ∈ Ioc 0 1) (hn : (N:ℝ) ≤ z⁻¹) (hc : scaleCoeff*z ≤ 1) :
    bandCost z⁻¹ (z^48) * surface univ + N * branchCost z⁻¹ (z^48) (z^24) ≤
      ENNReal.ofReal (z^16) := by
  have h := hz.1
  have hB := sphereFactorPos
  have hS : 0 ≤ surface.real univ := measureReal_nonneg
  have hf := ENNReal.mul_ne_top (bandCostFinite z⁻¹ (z^48)) (measure_ne_top surface univ)
  have hg := ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (branchFinite z⁻¹ (z^48) (z^24))
  rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hf,hg⟩)]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_add hf hg, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    branchReal (by positivity) (by positivity) (by positivity),
    show z^48/z^24 = z^24 by field_simp <;> ring]
  have he := scaledBand hz (by positivity) (pow_le_pow_of_le_one h.le hz.2 (by decide : 24 ≤ 48))
  have he' := scaledBand hz (by positivity : 0 ≤ z^24) le_rfl
  change _ * surface.real univ + _ ≤ _
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right he hS)
    (mul_le_mul hn (add_le_add (mul_le_mul_of_nonneg_right (add_le_add he he') hS) le_rfl)
      (by positivity) (by positivity))) ?_
  have hp := pow_le_pow_of_le_one h.le hz.2 (by decide : 20 ≤ 21)
  calc
    _ ≤ 16*sphereFactor*z^20*surface.real univ + z⁻¹ *
        ((16*sphereFactor*z^21+16*sphereFactor*z^21)*surface.real univ +
        ((z⁻¹)^3*sphereFactor)*(108*z^24*sphereFactor)) := by gcongr
    _ = scaleCoeff*z*z^19 := by unfold scaleCoeff; field_simp <;> ring
    _ ≤ 1*z^19 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ z^16 := by rw [one_mul]; exact pow_le_pow_of_le_one h.le hz.2 (by decide)
end P23081
