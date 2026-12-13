import ContactWeight
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField}

noncomputable def contactSeries (f : GasField) (d : ℝ) : TreeField :=
  fun _ t x => (factorialSeries d (contactWeight f d t) x).toReal

theorem contactSeriesAE (hd : 0 < d) (ht : 0 ≤ t) (f : GasField) (s : ℕ) :
    contactSeries f d s t =ᵐ[volume] physicalSeries f d t := by
  have ha := contactAgrees hd ht f
  filter_upwards [ae_all_iff.mpr (fun n => sliceMonotone hd ha.le s n),
    ae_all_iff.mpr (fun n => sliceMonotone hd ha.symm.le s n)] with x hx hy
  apply congrArg ENNReal.toReal
  exact tsum_congr fun n => congrArg (poissonWeight (d^2)⁻¹ n * ·) (le_antisymm (hx n) (hy n))

theorem CloudWindow.contactBound (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (D : TreeDomain) (U : ℝ) :
    TreeBound D (contactSeries f d) treeRadius treeSlope U (envelopeFactor d (3/2)) := by
  intro s t ht x _
  have hn : 0 ≤ tupleDensity freeCloud t x :=
    Finset.prod_nonneg fun i _ => (freePositive t (x i).1 (x i).2).le
  rw [contactSeries,abs_of_nonneg ENNReal.toReal_nonneg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (treeGaussian ht.1 x)
    (by unfold envelopeFactor; positivity : 0 ≤ envelopeFactor d (3/2)))
  apply ENNReal.toReal_le_of_le_ofReal (by unfold envelopeFactor; positivity)
  rw [← envelopeSum (by norm_num : (0:ℝ) < 3/2) s x d t]
  apply ENNReal.tsum_le_tsum
  intro n
  refine mul_le_mul_left' ?_ _
  exact lintegral_mono fun y => hw.contactEnvelope hd t _
end P23081
