import OrdinarySelection
import TensorVariation
open MeasureTheory Real Set Filter
namespace P23081
noncomputable section
def picked {s n : ℕ} (i : Fin s ↪ Fin n) (z : Sector n) : GasTuple s :=
  fun j => (z.1 (i j),z.2 (i j))

def draw (s : ℕ) (z : Cloud) : Measure (GasTuple s) :=
  ENNReal.ofReal ((z.1.descFactorial s : ℝ)⁻¹) •
    Measure.sum (fun i : Fin s ↪ Fin z.1 => Measure.dirac (picked i z.2))

variable {s : ℕ} {E : Set (GasTuple s)}
theorem drawApply (hE : MeasurableSet E) (z : Cloud) :
    draw s z E = ENNReal.ofReal ((z.1.descFactorial s : ℝ)⁻¹) *
      ∑ i : Fin s ↪ Fin z.1, E.indicator (1 : GasTuple s → ENNReal) (picked i z.2) := by
  rw [draw,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ hE,tsum_fintype]
  simp_rw [Measure.dirac_apply' _ hE]

theorem drawEventMeas (hE : MeasurableSet E) : Measurable (fun z => draw s z E) := by
  apply cloudMeas
  intro n
  simp_rw [drawApply hE]
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro i _
  have hi : Measurable (picked i) := by unfold picked; fun_prop
  exact (measurable_const.indicator hE).comp hi

theorem drawMeas (s : ℕ) : Measurable (draw s) :=
  Measure.measurable_of_measurable_coe _ (fun _ => drawEventMeas)

theorem drawMass (s : ℕ) (z : Cloud) : draw s z univ = ENNReal.ofReal (eligible s z) := by
  rw [drawApply MeasurableSet.univ]
  simp only [indicator_univ,Pi.one_apply,Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  unfold eligible
  split
  · next h => rw [inv_mul_cancel₀ (by exact_mod_cast (Nat.descFactorial_pos.mpr h).ne')]
  · next h => simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]

def drawEvent (E : Set (GasTuple s)) (z : Cloud) := (draw s z E).toReal

theorem drawLe (E : Set (GasTuple s)) (z : Cloud) : draw s z E ≤ 1 := by
  refine (measure_mono (subset_univ E)).trans ?_
  rw [drawMass,eligible]
  split <;> simp

theorem drawBounds (E : Set (GasTuple s)) (z : Cloud) : drawEvent E z ∈ Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using drawLe E z)⟩

theorem drawOne (s : ℕ) (z : Cloud) : drawEvent (univ : Set (GasTuple s)) z = eligible s z := by
  rw [drawEvent,drawMass,ENNReal.toReal_ofReal]
  unfold eligible
  split <;> simp
end
end P23081
