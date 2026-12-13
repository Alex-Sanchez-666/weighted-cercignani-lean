import PairedSeries
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField} {s : ℕ}

noncomputable def fluxTerm (f : GasField) (d : ℝ) (k : ℕ) : TreeField :=
  fun _ t x => (poissonWeight (d^2)⁻¹ k * sliceMass (incomingWeight f d t) k x).toReal

theorem CloudWindow.fluxTermSum (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (t : ℝ) (x : GasTuple s) :
    HasSum (fun k => fluxTerm f d k s t x) (incomingSeries f d s t x) := by
  have hb : factorialSeries d (incomingWeight f d t) x ≤
      factorialSeries d (freeEnvelope d t (3/2)) x :=
    ENNReal.tsum_le_tsum fun n => mul_le_mul_left'
      (lintegral_mono fun y => hw.incomingEnvelope hd t (packSector (n+s) (tupleJoin (x,y)))) _
  rw [envelopeSum (by norm_num : (0:ℝ) < 3/2)] at hb
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  unfold factorialSeries at hf
  have hh := ENNReal.hasSum_toReal hf
  rw [← ENNReal.tsum_toReal_eq (fun k => ne_top_of_le_ne_top hf (ENNReal.le_tsum k))] at hh
  exact hh

theorem CloudWindow.fluxTermJoint (hw : CloudWindow h T e A B f) (hd : 0 < d) (s n : ℕ) :
    Measurable (Function.uncurry (fluxTerm f d n s)) := by
  apply Measurable.ennreal_toReal
  apply Measurable.const_mul
  have hm : Measurable (fun z : (ℝ × GasTuple s) × GasTuple n => tupleJoin (z.1.2,z.2)) :=
    (tupleSplit (tupleOrder s n)).symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  have hs : Measurable (fun x : GasTuple (n+s) => ((fun i : Fin (n+s) => (x i).1),(fun i : Fin (n+s) => (x i).2))) := by
    fun_prop
  exact ((hw.incomingMeas hd (n+s)).comp ((hs.comp hm).prodMk measurable_fst.fst)).lintegral_prod_right'

noncomputable def sectorFlux (f : GasField) (d : ℝ) (k : ℕ) (t : ℝ)
    (x : GasTuple s) (i : Fin s) (w n : R3) :=
  inner ℝ ((x i).2-w) n * fluxTerm f d k (s+1) t (attachParticle d x i w n)

theorem CloudWindow.fluxPair (hw : CloudWindow h T e A B f) (hd : 0 < d) (t : ℝ)
    (x : GasTuple s) (i : Fin s) (w n : R3) :
    PairedSeries (fun k => sectorFlux f d k t x i w n)
      (fun k => |sectorFlux f d k t x i w n|) (inFlux f d t x i w n) |inFlux f d t x i w n| := by
  have ha := hw.fluxTermSum hd t (attachParticle d x i w n)
  refine ⟨ha.mul_left _,?_,fun _ => le_rfl⟩
  simp only [sectorFlux,inFlux,abs_mul,fluxTerm,incomingSeries,abs_of_nonneg ENNReal.toReal_nonneg]
  exact ha.mul_left _
end P23081
