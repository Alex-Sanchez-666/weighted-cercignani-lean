import FastSlow
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def mm (v : Vel d) := ENNReal.ofReal (maxwell v)
def dens (f : Vel d → ℝ) (v : Vel d) := ENNReal.ofReal (f v)
def deviation (f : Vel d → ℝ) (v : Vel d) := √(f v) - √(maxwell v)
def devSq (f : Vel d → ℝ) (v : Vel d) := ENNReal.ofReal ((deviation f v)^2)
def weighted (f : Vel d → ℝ) (W : ℝ → ℝ≥0∞) (v : Vel d) := W ‖v‖ * devSq f v
def normCost (f : Vel d → ℝ) (W : ℝ → ℝ≥0∞) := ∫⁻ v, weighted f W v
def tailCost (f : Vel d → ℝ) (W : ℝ → ℝ≥0∞) (R : ℝ) :=
  ∫⁻ v in {v : Vel d | R < ‖v‖}, weighted f W v

variable {f : Vel d → ℝ} {W : ℝ → ℝ≥0∞}

@[fun_prop] lemma mm_meas : Measurable (mm (d:=d)) := maxwell_cont.measurable.ennreal_ofReal
@[fun_prop] lemma dens_meas (hf : Measurable f) : Measurable (dens f) := hf.ennreal_ofReal
@[fun_prop] lemma deviation_meas (hf : Measurable f) : Measurable (deviation f) := by
  unfold deviation; fun_prop
@[fun_prop] lemma devSq_meas (hf : Measurable f) : Measurable (devSq f) := by
  unfold devSq; fun_prop
@[fun_prop] lemma weighted_meas (hf : Measurable f) (hW : Measurable W) :
    Measurable (weighted f W) := (hW.comp measurable_norm).mul (devSq_meas hf)

lemma devSq_le (hp : ∀ x, 0 ≤ f x) (v : Vel d) : devSq f v ≤ dens f v + mm v := by
  unfold devSq deviation dens mm
  rw [← ENNReal.ofReal_add (hp v) (maxwell_pos v).le]
  exact ENNReal.ofReal_le_ofReal (by
    nlinarith [sq_sqrt (hp v),sq_sqrt (maxwell_pos v).le,
      mul_nonneg (sqrt_nonneg (f v)) (sqrt_nonneg (maxwell v))])

lemma root_prod_sq (hp : ∀ x, 0 ≤ f x) (p : Phase d) :
    ENNReal.ofReal ((deviation f p.1 * √(f p.2))^2) = devSq f p.1 * dens f p.2 := by
  rw [mul_pow,sq_sqrt (hp _),ENNReal.ofReal_mul (sq_nonneg _)]
  rfl

lemma max_prod_sq (p : Phase d) :
    ENNReal.ofReal ((√(maxwell p.1) * deviation f p.2)^2) = mm p.1 * devSq f p.2 := by
  rw [mul_pow,sq_sqrt (maxwell_pos _).le,ENNReal.ofReal_mul (maxwell_pos _).le]
  rfl

lemma sum_sq_le (x y : ℝ) :
    ENNReal.ofReal ((x+y)^2) ≤ 2 * (ENNReal.ofReal (x^2)+ENNReal.ofReal (y^2)) := by
  have h : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] using ENNReal.ofReal_le_ofReal h

lemma pair_sq_le (hp : ∀ x, 0 ≤ f x) (p : Phase d) :
    ENNReal.ofReal ((fluctPair f p)^2) ≤
      2 * (devSq f p.1 * dens f p.2 + mm p.1 * devSq f p.2) := by
  rw [fluctPair,fluct_decomp hp,← root_prod_sq hp,← max_prod_sq]
  exact sum_sq_le _ _

lemma path_pointwise (hp : ∀ x, 0 ≤ f x) (p q : Phase d) :
    devSq f p.1 * dens f p.2 ≤
      4 * (deltaSq (fluctPair f) (p,q) + mm p.1 * devSq f p.2 +
        devSq f q.1 * dens f q.2 + mm q.1 * devSq f q.2) := by
  have he : deviation f p.1 * √(f p.2) =
      (fluctPair f p - fluctPair f q) + (- (√(maxwell p.1) * deviation f p.2)) +
        fluctPair f q := by
    unfold fluctPair
    rw [fluct_decomp hp]
    unfold deviation
    ring
  rw [← root_prod_sq hp,he]
  refine (sum_sq_le _ _).trans ?_
  have hi := sum_sq_le (fluctPair f p - fluctPair f q) (-(√(maxwell p.1) * deviation f p.2))
  rw [neg_sq,max_prod_sq,sub_sq_comm] at hi
  have hh := add_le_add hi (pair_sq_le hp q)
  refine (mul_le_mul_of_nonneg_left hh (zero_le 2)).trans ?_
  dsimp only [deltaSq]
  exact le_of_eq (by ring)
end P23081.V3

