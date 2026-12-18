import PrimitiveProduct
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}

noncomputable def freeTrack (t : ℝ) (x : GasTuple s) (r : ℝ) : GasTuple s :=
  fun i => (back t r (x i).1 (x i).2,(x i).2)

noncomputable def productField (f : GasField) : TreeField :=
  fun _ t => tupleDensity f t

theorem freeTrackEnd (t : ℝ) (x : GasTuple s) : freeTrack t x t = x := by
  funext i
  simp [freeTrack,back]

theorem CloudWindow.alongPrimitive (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (z : GasState) :
    TimePrimitive t (fun r => f r (back t r z.1 z.2) z.2)
      (fun r => gasQ (f r (back t r z.1 z.2)) (f r (back t r z.1 z.2)) z.2) := by
  refine ⟨alongInt hw.mild.control hw.mild.control hw.time.small ht z.1 z.2,?_⟩
  intro r hr
  rw [hw.mild.law r ⟨hr.1,hr.2.trans ht.2⟩,hw.mild.law 0 ⟨le_rfl,ht.1.trans ht.2⟩]
  simp only [duhamel,backCompose,Ioc_self,setIntegral_empty,add_zero]

theorem CloudWindow.productPrimitive (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x : GasTuple s) :
    TimePrimitive t (fun r => tupleDensity f r (freeTrack t x r))
      (fun r => ∑ i, signedBranch 0 (tupleDensity f r) (freeTrack t x r) i) := by
  have hh := TimePrimitive.product Finset.univ
    (fun i r => f r (back t r (x i).1 (x i).2) (x i).2)
    (fun i r => gasQ (f r (back t r (x i).1 (x i).2)) (f r (back t r (x i).1 (x i).2)) (x i).2)
    (fun i => hw.alongPrimitive ht (x i))
  have he : ∀ᵐ r ∂volume.restrict (Ioc 0 t),
      (∑ i, gasQ (f r (freeTrack t x r i).1) (f r (freeTrack t x r i).1) (freeTrack t x r i).2 *
        otherFactors f r (freeTrack t x r) i) =
      ∑ i, signedBranch 0 (tupleDensity f r) (freeTrack t x r) i := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp_rw [hw.zeroBranch (show r ∈ Icc 0 T from ⟨hr.1.le,hr.2.trans ht.2⟩)]
  refine ⟨hh.int.congr he,?_⟩
  intro r hr
  exact (hh.eqn r hr).trans (congrArg (_ + ·) (integral_congr_ae
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hr.2) le_rfl) he)))

theorem CloudWindow.zeroHierarchy (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (x : GasTuple s) :
    productField f s t x = productField f s 0 (freeTrack t x 0) +
      fluxAlong 0 t (freeTrack t x) (productField f) := by
  have hh := (hw.productPrimitive ht x).eqn t (right_mem_Icc.mpr ht.1)
  rw [freeTrackEnd] at hh
  exact hh
end P23081
