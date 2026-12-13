import TiltGap
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}

theorem energyMeas (s : ℕ) : Measurable (treeEnergy (s := s)) := by
  unfold treeEnergy; fun_prop

theorem tiltRaise (r a u : ℝ) (t : ℝ) (x : GasTuple s) :
    growing (tiltTuple a t x) (treeEnergy x) r ≤ tiltTuple u t x
      ↔ spatialSlope*r*treeEnergy x ≤ (u-a)*tupleWeight t x := by
  rw [growing,tiltForm,tiltForm,← exp_add,exp_le_exp]
  constructor <;> intro hh <;> linarith

theorem tiltHigh (ha : a ≤ u) (t : ℝ) (hx : E ≤ treeEnergy x) :
    tiltTuple a t x ≤ exp (-(u-a)*E) * tiltTuple u t x := by
  rw [tiltForm,tiltForm,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (hx.trans (energyWeight t x)) (sub_nonneg.mpr ha)]

theorem tiltTailMass (ha : a ∈ Icc 0 (1/8:ℝ)) (hu : u ∈ Icc a (1/8:ℝ))
    (t E : ℝ) (s : ℕ) :
    (∫ x : GasTuple s in {x | E ≤ treeEnergy x}, tiltTuple a t x) ≤
      exp (s*(u*tiltCost) - (u-a)*E) := by
  have hi := tiltIntegralBound ha t s
  have hj := tiltIntegralBound (show u ∈ Icc 0 (1/8:ℝ) from ⟨ha.1.trans hu.1,hu.2⟩) t s
  have hm : MeasurableSet {x : GasTuple s | E ≤ treeEnergy x} :=
    measurableSet_le measurable_const (energyMeas s)
  rw [← integral_indicator hm]
  have hh : (∫ x : GasTuple s, exp (-(u-a)*E) * tiltTuple u t x) ≤
      exp (s*(u*tiltCost) - (u-a)*E) := by
    rw [integral_const_mul,sub_eq_neg_add (s*(u*tiltCost)),← neg_mul,exp_add]
    exact mul_le_mul_of_nonneg_left hj.2 (exp_pos _).le
  refine (integral_mono (hi.1.indicator hm) (hj.1.const_mul _) ?_).trans hh
  intro x
  by_cases hx : x ∈ {z : GasTuple s | E ≤ treeEnergy z}
  · rw [indicator_of_mem hx]
    exact tiltHigh hu.1 t hx
  rw [indicator_of_notMem hx]
  exact mul_nonneg (exp_pos _).le (tiltPos _ _ _).le

theorem tiltMassLog (hd : d ∈ Ioc 0 1) (hs : (s:ℝ) ≤ |log d|) (ha : 0 ≤ a) :
    exp (s*(a*tiltCost)) ≤ d^(-(a*tiltCost)) := by
  rw [rpow_def_of_pos hd.1,exp_le_exp,mul_neg,← neg_mul]
  rw [abs_of_nonpos (log_nonpos hd.1.le hd.2)] at hs
  exact mul_le_mul_of_nonneg_right hs (mul_nonneg ha tiltCostNonneg)

theorem tiltTailLog (hd : d ∈ Ioc 0 1) (hs : (s:ℝ) ≤ |log d|) (ha : a ∈ Icc 0 (1/8:ℝ))
    (hu : u ∈ Icc a (1/8:ℝ)) (hE : (b+u*tiltCost)*|log d| ≤ (u-a)*E) (t : ℝ) :
    (∫ x : GasTuple s in {x | E ≤ treeEnergy x}, tiltTuple a t x) ≤ d^b := by
  refine (tiltTailMass ha hu t E s).trans ?_
  rw [rpow_def_of_pos hd.1,exp_le_exp]
  have hh := mul_le_mul_of_nonneg_right hs (mul_nonneg (ha.1.trans hu.1) tiltCostNonneg)
  rw [abs_of_nonpos (log_nonpos hd.1.le hd.2)] at hh hE
  linarith
end P23081
