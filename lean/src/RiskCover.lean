import RiskUnion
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

theorem weightBox (ht : t ∈ Icc 0 1) (hR : 0 < R) (hx : tupleWeight t x ≤ R^2)
    (i : Fin s) : ‖(x i).1‖ ≤ 2*R ∧ ‖(x i).2‖ ≤ R := by
  have hh : gasWeight t (x i) ≤ R^2 :=
    (Finset.single_le_sum (f := fun j => gasWeight t (x j))
      (fun _ _ => zero_le_one.trans (weightOne _ _)) (Finset.mem_univ i)).trans hx
  unfold gasWeight cloudY at hh
  have hv : ‖(x i).2‖ ≤ R := by nlinarith [sq_nonneg ‖(x i).1-t • (x i).2‖]
  have hu : ‖(x i).1-t • (x i).2‖ ≤ R := by nlinarith [sq_nonneg ‖(x i).2‖]
  have hj := norm_add_le ((x i).1-t • (x i).2) (t • (x i).2)
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at hj
  exact ⟨by linarith [mul_le_of_le_one_left (norm_nonneg (x i).2) ht.2],hv⟩

theorem outsideRisk (hd : 0 < d) (ht : t ∈ Icc 0 1) (hR : 0 < R)
    (hx : tupleWeight t x ≤ R^2) (ho : x ∉ riskUnion d η R s) : ClearPast d η t x := by
  intro i j hij
  obtain ⟨hi,hv⟩ := weightBox ht hR hx i
  have hi' : (x i).1 ∈ closedBall (0:R3) (2*R) := by simpa using hi
  have hv' : (x i).2 ∈ closedBall (0:R3) R := by simpa using hv
  have hn : x i ∉ pairRisk d η R (x j) := fun h => ho (mem_iUnion.mpr ⟨(i,j),hij,h⟩)
  constructor
  · by_contra! h
    exact hn (Or.inl ⟨hi',by simpa [mem_closedBall,dist_eq_norm] using h.le⟩)
  intro b _
  have he : OffLine (2*d) ((x i).2-(x j).2) ((x i).1-(x j).1) :=
    of_not_not fun h => hn (Or.inr ⟨hi',hv',h⟩)
  exact lt_of_lt_of_le (by linarith : d < 2*d) (he b)

theorem tiltWeightTail (ha : a ∈ Icc 0 (1/8:ℝ)) (hu : u ∈ Icc a (1/8:ℝ))
    (t E : ℝ) (s : ℕ) :
    (∫ x : GasTuple s in {x | E ≤ tupleWeight t x}, tiltTuple a t x) ≤
      exp (s*(u*tiltCost) - (u-a)*E) := by
  have hi := tiltIntegralBound ha t s
  have hj := tiltIntegralBound (show u ∈ Icc 0 (1/8:ℝ) from ⟨ha.1.trans hu.1,hu.2⟩) t s
  have hm : MeasurableSet {x : GasTuple s | E ≤ tupleWeight t x} :=
    measurableSet_le measurable_const (tupleWeightMeas s t)
  rw [← integral_indicator hm]
  have hh : (∫ x : GasTuple s, exp (-(u-a)*E) * tiltTuple u t x) ≤
      exp (s*(u*tiltCost) - (u-a)*E) := by
    rw [integral_const_mul,sub_eq_neg_add (s*(u*tiltCost)),← neg_mul,exp_add]
    exact mul_le_mul_of_nonneg_left hj.2 (exp_pos _).le
  refine (integral_mono (hi.1.indicator hm) (hj.1.const_mul _) ?_).trans hh
  intro x
  by_cases hx : x ∈ {z : GasTuple s | E ≤ tupleWeight t z}
  · rw [indicator_of_mem hx]
    change tiltTuple a t x ≤ exp (-(u-a)*E)*tiltTuple u t x
    rw [tiltForm,tiltForm,← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (show E ≤ tupleWeight t x from hx) (sub_nonneg.mpr hu.1)]
  rw [indicator_of_notMem hx]
  exact mul_nonneg (exp_pos _).le (tiltPos _ _ _).le
end P23081
