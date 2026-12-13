import SharpPaper
import Bracket
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

variable {k a b q : ℝ} {g : ℝ → ℝ}

variable {u : R3 → ℝ}

def MomentFinite (u : R3 → ℝ) := ∀ a : Coeff, Integrable (fun x => M x*u x*mode a x)

theorem compactFinite (hu : Continuous u) (hc : HasCompactSupport u) : MomentFinite u := by
  intro a
  have hm : Continuous M := by unfold M gaussian; fun_prop
  exact ((hm.mul hu).mul (modeCont a)).integrable_of_hasCompactSupport hc.mul_left.mul_right

theorem gramFinite (a : Coeff) : MomentFinite (mode a) := by
  intro b
  apply ((modeInt 0 a).add (modeInt 0 b)).mono'
  · unfold M gaussian mode; fun_prop
  filter_upwards with x
  simp only [Pi.add_apply,Real.norm_eq_abs,rpow_zero,mul_one]
  have hm := Mpos x
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hm.le (sq_nonneg (mode a x + mode b x)),
    mul_nonneg hm.le (sq_nonneg (mode a x - mode b x)),mul_nonneg hm.le (sq_nonneg (mode a x)),
    mul_nonneg hm.le (sq_nonneg (mode b x))]

theorem modeMul (t : ℝ) (a : Coeff) (x : R3) : mode (t • a) x = t*mode a x := by
  simp only [mode,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_left]
  ring

noncomputable def testingDual (hu : MomentFinite u) : Module.Dual ℝ Coeff where
  toFun a := ∫ x, M x*u x*mode a x
  map_add' a b := by
    simp only [modeSum,mul_add,integral_add (hu a) (hu b)]
  map_smul' t a := by
    simp only [modeMul,RingHom.id_apply,smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring

noncomputable def modeGram : Coeff →ₗ[ℝ] Module.Dual ℝ Coeff where
  toFun a := testingDual (gramFinite a)
  map_add' a b := by
    apply LinearMap.ext; intro c
    change (∫ x, M x*mode (a+b) x*mode c x) = (∫ x, M x*mode a x*mode c x) + ∫ x, M x*mode b x*mode c x
    simp only [modeSum,mul_add,add_mul,integral_add (gramFinite a c) (gramFinite b c)]
  map_smul' t a := by
    apply LinearMap.ext; intro c
    change (∫ x, M x*mode (t • a) x*mode c x) = t*(∫ x, M x*mode a x*mode c x)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [modeMul]
    ring
end P23081
