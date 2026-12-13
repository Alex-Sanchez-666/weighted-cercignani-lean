import TraceDeficit
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem CloudWindow.traceL1 (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : t ∈ Icc 0 T) (hu : t ≤ treeWindow) (s n : ℕ)
    (hn : deficitDepth d s ≤ n) :
    (∫ x : GasTuple s, |physicalSeries f d t x - tupleDensity f t x|) ≤
      2*((∫ x : GasTuple s, traceDeficit f d t n x) + d) := by
  let u := d / rootBase^s
  have hb := zero_lt_one.trans_le rootBaseOne
  have hv : 0 < u := by unfold u; positivity
  have ho := (hw.physicalDensity hp hd ht.1 s).2
  have hi := hw.tupleInt ht s
  have hj := hw.deficitInt hd ht s n
  obtain ⟨hr,hr'⟩ := rootTupleInt s t
  have hk := hr.const_mul u
  have he : (∫ x : GasTuple s, |physicalSeries f d t x - tupleDensity f t x|) ≤
      ∫ x : GasTuple s, (physicalSeries f d t x - tupleDensity f t x) +
        2*(traceDeficit f d t n x + u * rootTuple t x) := by
    apply integral_mono_ae (ho.int.sub hi).abs ((ho.int.sub hi).add ((hj.add hk).const_mul 2))
    filter_upwards [hw.tracePhysical hp hd ⟨ht.1,hu⟩ s] with x hx
    exact deficitScalar (ho.nonneg x) hv.le (Finset.prod_nonneg fun i _ => rootMajorNonneg t (x i))
      (hw.rootProduct ht x) ((hx n).trans ((mul_le_mul_of_nonneg_left (capCeiling hu x)
        (by positivity)).trans (traceDepthBound (sq_pos_of_pos hv) s hn)))
  have hadd := integral_add (ho.int.sub hi) ((hj.add hk).const_mul 2)
  simp only [Pi.sub_apply,Pi.add_apply] at hadd
  rw [hadd,integral_sub ho.int hi,
    tupleMass (hw.unitMass hp ht),integral_const_mul,integral_add hj hk,integral_const_mul] at he
  have hh : u * (∫ x : GasTuple s, rootTuple t x) ≤ d :=
    (mul_le_mul_of_nonneg_left hr' hv.le).trans_eq (div_mul_cancel₀ d (by positivity))
  linarith [(hw.physicalMass hp hd ht.1 s).2]
end P23081
