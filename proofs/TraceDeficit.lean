import TraceMajor
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

noncomputable def deficitDepth (d : ℝ) (s : ℕ) := traceDepth ((d / rootBase^s)^2) s

theorem deficitDepthLog (hd : 0 < d) (hs : (s:ℝ) ≤ |log d|) :
    (deficitDepth d s:ℝ) ≤
      (log treeRadius + 2*(1+log rootBase)) / log 2 * |log d| + 1 := by
  have hr := log_nonneg treeRadiusOne
  have hb := log_nonneg rootBaseOne
  have hp := zero_lt_one.trans_le rootBaseOne
  have h2 : 0 < log 2 := log_pos (by norm_num)
  unfold deficitDepth traceDepth
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add_right ?_ _)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ h2.le
  rw [log_pow,log_div hd.ne' (by positivity),log_pow,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hh := abs_sub (log d) ((s:ℝ)*log rootBase)
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg s) hb)] at hh
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hs hb,mul_le_mul_of_nonneg_right hs hr]

noncomputable def traceDeficit (f : GasField) (d t : ℝ) (n : ℕ) (x : GasTuple s) :=
  max (tupleDensity f t x - max (traceIterate d (incomingSeries f d) n s t x) 0) 0

theorem CloudWindow.deficitInt (hw : CloudWindow h T e A B f)
    (hd : 0 < d) (ht : t ∈ Icc 0 T) (s n : ℕ) :
    Integrable (traceDeficit f d t n : GasTuple s → ℝ) := by
  have hm : TreeMeas (incomingSeries f d) := hw.incomingJoint hd
  have ha : Measurable (traceIterate d (incomingSeries f d) n s t) :=
    (hm.iterate d n s).comp (measurable_const.prodMk measurable_id)
  apply (hw.tupleInt ht s).mono' (((hw.tupleMeas s t).sub (ha.max measurable_const)).max
    measurable_const).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (le_max_right _ _)) (Finset.prod_nonneg fun i _ => hw.mild.nonneg t ht _ _)

theorem deficitScalar {a b c u v : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : b ≤ v^2) (hc : |a-c| ≤ u^2) :
    |a-b| ≤ a-b+2*(max (b-max c 0) 0 + u*v) := by
  have hl : b-a ≤ max (b-max c 0) 0 + u*v := by
    rcases le_total v u with h|h
    · nlinarith [le_max_right (b-max c 0) 0]
    have he : max c 0 ≤ a+u^2 := max_le (by linarith [(abs_le.mp hc).1]) (by positivity)
    nlinarith [le_max_left (b-max c 0) 0]
  exact abs_le.mpr ⟨by linarith,by linarith [le_max_right (b-max c 0) 0,mul_nonneg hu hv]⟩
end P23081
