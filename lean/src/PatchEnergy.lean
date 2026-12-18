import DirReach
import BandOverlap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def edge (a : ℝ → ℝ≥0∞) (Z : Dir d → ℝ) (k : Dir d) :=
  ∫⁻ σ, a (arc (k,σ)) * inc Z (k,σ) ∂surf d
def form (a : ℝ → ℝ≥0∞) (Z : Dir d → ℝ) :=
  ∫⁻ k, edge a Z k ∂surf d
def fee (a : ℝ → ℝ≥0∞) (Z : Dir d → ℝ) (x y : Dir d) :=
  edge a Z x + edge a Z y + form a Z

variable {a : ℝ → ℝ≥0∞} {Z : Dir d → ℝ}
@[fun_prop] theorem edge_meas (ha : Measurable a) (hZ : Measurable Z) : Measurable (edge a Z) :=
  ((ha.comp arc_cont.measurable).mul (inc_meas hZ)).lintegral_prod_right'

theorem form_eq (ha : Measurable a) (hZ : Measurable Z) :
    form a Z = ∫⁻ p, a (arc p) * inc Z p ∂surfPair d :=
  (lintegral_prod _ ((ha.comp arc_cont.measurable).mul (inc_meas hZ)).aemeasurable).symm

theorem inc_swap (Z : Dir d → ℝ) (x y : Dir d) : inc Z (x,y) = inc Z (y,x) := by
  simp only [inc]; rw [sub_sq_comm]

theorem inc_tri (Z : Dir d → ℝ) (x y z : Dir d) :
    inc Z (x,z) ≤ 2 * (inc Z (x,y) + inc Z (y,z)) := by
  have h : (Z z - Z x)^2 ≤ 2 * ((Z y-Z x)^2 + (Z z-Z y)^2) := by
    nlinarith [sq_nonneg (2*Z y-Z z-Z x)]
  simpa [inc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_add
    (sq_nonneg _) (sq_nonneg _)] using ENNReal.ofReal_le_ofReal h

theorem combine_fee {C D : ℝ≥0∞} (x y z : Dir d)
    (h₁ : inc Z (x,y) ≤ C * fee a Z x y) (h₂ : inc Z (y,z) ≤ D * fee a Z y z) :
    inc Z (x,z) ≤ 2 * (C+D) * (fee a Z x z + edge a Z y) := by
  refine (inc_tri Z x y z).trans ?_
  rw [mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  refine add_le_add (h₁.trans ?_) (h₂.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (zero_le _)
    calc
      _ ≤ fee a Z x y + edge a Z z := le_self_add
      _ = _ := by unfold fee; ring
  · apply mul_le_mul_of_nonneg_left _ (zero_le _)
    calc
      _ ≤ fee a Z y z + edge a Z x := le_self_add
      _ = _ := by unfold fee; ring

theorem average_fee {S : Set (Dir d)} {C : ℝ≥0∞}
    (hS : MeasurableSet S) (hs : 0 < surf d S) (hc : C ≠ ⊤)
    {x y : Dir d} (h : ∀ z ∈ S, inc Z (x,y) ≤ C * (fee a Z x y + edge a Z z)) :
    inc Z (x,y) ≤ (surf d S)⁻¹ * (C * (surf d S + 1)) * fee a Z x y := by
  have hh := setLIntegral_mono' (μ:=surf d) (f:=fun _ => inc Z (x,y))
    (g:=fun z => C * (fee a Z x y + edge a Z z)) hS h
  rw [setLIntegral_const,lintegral_const_mul' _ _ hc,lintegral_add_left measurable_const,
    setLIntegral_const] at hh
  rw [mul_assoc, mul_assoc]
  apply (ENNReal.mul_le_mul_left hs.ne' (measure_ne_top _ _)).mp
  rw [← mul_assoc,ENNReal.mul_inv_cancel hs.ne' (measure_ne_top _ _),one_mul,mul_comm (surf d S)]
  refine hh.trans ?_
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  rw [add_mul,one_mul,mul_comm (surf d S)]
  exact add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans (le_add_self))

end P23081.V3

