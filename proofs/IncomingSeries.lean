import IncomingMeasure
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField}

noncomputable def incomingSeries (f : GasField) (d : ℝ) : TreeField :=
  fun _ t x => (factorialSeries d (incomingWeight f d t) x).toReal

theorem incomingSeriesAE (hd : 0 < d) (ht : 0 ≤ t) (f : GasField) (s : ℕ) :
    incomingSeries f d s t =ᵐ[volume] physicalSeries f d t := by
  have ha := incomingAgrees hd ht f
  filter_upwards [ae_all_iff.mpr (fun n => sliceMonotone hd ha.le s n),
    ae_all_iff.mpr (fun n => sliceMonotone hd ha.symm.le s n)] with x hx hy
  apply congrArg ENNReal.toReal
  exact tsum_congr fun n => congrArg (poissonWeight (d^2)⁻¹ n * ·) (le_antisymm (hx n) (hy n))

theorem CloudWindow.incomingEnvelope (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (t : ℝ) (z : Cloud) : incomingWeight f d t z ≤ freeEnvelope d t (3/2) z := by
  have hb (v) : perturb h e v ≤ 3/2 := by
    unfold perturb
    linarith [(abs_le.mp (hw.small v)).2]
  unfold incomingWeight
  split
  · subst t; exact hw.startEnvelope (by norm_num) hb _ d
  split
  · rename_i ha
    exact (hw.startEnvelope (by norm_num) hb _ d).trans
      (freeEnvelopePath hd (backwardPath ha.choose_spec) _)
  exact zero_le _

theorem incomingZero (f : GasField) (d : ℝ) (s : ℕ) :
    incomingSeries f d s 0 = contactSeries f d s 0 := by
  funext x
  have he : incomingWeight f d 0 = startWeight f d := funext fun z => by simp [incomingWeight]
  rw [incomingSeries,contactSeries,contactAtZero,he]

theorem CloudWindow.incomingJoint (hw : CloudWindow h T e A B f) (hd : 0 < d) (s : ℕ) :
    Measurable (Function.uncurry (incomingSeries f d s)) := by
  apply Measurable.ennreal_toReal
  apply Measurable.ennreal_tsum
  intro n
  apply Measurable.const_mul
  have hm : Measurable (fun z : (ℝ × GasTuple s) × GasTuple n => tupleJoin (z.1.2,z.2)) :=
    (tupleSplit (tupleOrder s n)).symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  have hs : Measurable (fun x : GasTuple (n+s) => ((fun i : Fin (n+s) => (x i).1),(fun i : Fin (n+s) => (x i).2))) := by
    fun_prop
  exact ((hw.incomingMeas hd (n+s)).comp ((hs.comp hm).prodMk measurable_fst.fst)).lintegral_prod_right'
theorem CloudWindow.incomingBound (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (D : TreeDomain) (U : ℝ) :
    TreeBound D (incomingSeries f d) treeRadius treeSlope U (envelopeFactor d (3/2)) := by
  intro s t ht x _
  have hn : 0 ≤ tupleDensity freeCloud t x :=
    Finset.prod_nonneg fun i _ => (freePositive t (x i).1 (x i).2).le
  rw [incomingSeries,abs_of_nonneg ENNReal.toReal_nonneg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (treeGaussian ht.1 x)
    (by unfold envelopeFactor; positivity : 0 ≤ envelopeFactor d (3/2)))
  apply ENNReal.toReal_le_of_le_ofReal (by unfold envelopeFactor; positivity)
  rw [← envelopeSum (by norm_num : (0:ℝ) < 3/2) s x d t]
  apply ENNReal.tsum_le_tsum
  intro n
  refine mul_le_mul_left' ?_ _
  exact lintegral_mono fun y => hw.incomingEnvelope hd t _
end P23081
