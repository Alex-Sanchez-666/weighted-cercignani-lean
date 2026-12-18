import EntropyChain
open MeasureTheory Real Set Filter Topology
namespace P23081
noncomputable def qSection (f : GasField) (t : ℝ) (z : GasState) :=
  gasQ (f t z.1) (f t z.1) z.2
noncomputable def entropySource (f : GasField) (t : ℝ) (z : GasState) :=
  (1+log (gasSection f t z))*qSection f t z
noncomputable def travel (t s : ℝ) (z : GasState) : GasState := (back t s z.1 z.2,z.2)
noncomputable def kineticH (f : GasField) (t : ℝ) (z : GasState) :=
  gasSection f t z*log (gasSection f t z)

variable {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}
theorem CloudWindow.pathFormula (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (z : GasState)
    (s : ℝ) (hs : s ∈ Icc 0 t) :
    gasSection f s (travel t s z) = gasSection f 0 (travel t 0 z) +
      primitive (fun r => qSection f r (travel t r z)) s := by
  unfold gasSection travel
  dsimp
  rw [hw.mild.law s ⟨hs.1,hs.2.trans ht.2⟩,hw.mild.law 0 (left_mem_Icc.mpr hw.time.pos.le)]
  unfold duhamel primitive qSection
  simp only [backCompose,Ioc_self,Measure.restrict_empty,integral_zero_measure,add_zero]

theorem CloudWindow.pathMass (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (z : GasState) :
    gasSection f t z - gasSection f 0 (travel t 0 z) =
      ∫ s in Ioc 0 t, qSection f s (travel t s z) := by
  have he := hw.pathFormula ht z t (right_mem_Icc.mpr ht.1)
  rw [show travel t t z = z by simp [travel,back]] at he
  exact sub_eq_iff_eq_add'.mpr he

theorem CloudWindow.pathEntropy (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T) (z : GasState) :
    IntegrableOn (fun s => entropySource f s (travel t s z)) (Ioc 0 t) ∧
    kineticH f t z - kineticH f 0 (travel t 0 z) =
      ∫ s in Ioc 0 t, entropySource f s (travel t s z) := by
  have hi : IntegrableOn (fun r => qSection f r (travel t r z)) (Ioc 0 t) :=
    alongInt hw.mild.control hw.mild.control hw.time.small ht z.1 z.2
  have he := entropyChain (f := fun s => gasSection f s (travel t s z)) ht.1 hi
    (hw.pathFormula ht z) (fun s hs =>
      hw.mild.strictPos hw.time hw.small ⟨hs.1,hs.2.trans ht.2⟩ _ _)
  dsimp only at he
  rw [show travel t t z = z by simp [travel,back]] at he
  exact he
end P23081
