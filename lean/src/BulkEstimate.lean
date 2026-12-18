import MeanControl
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric

def bulk (R : ℝ) (u : Vel d → ℝ) :=
  ∫⁻ x in closedBall (0:Vel d) R, ENNReal.ofReal ((u x)^2)

def tail2 (R : ℝ) (u : Vel d → ℝ) :=
  offBall R (fun x => ENNReal.ofReal ((u x)^2))

theorem mass_split (u : Vel d → ℝ) (R : ℝ) : sqCost u = bulk R u + tail2 R u := by
  rw [sqCost,← lintegral_add_compl _ (show MeasurableSet (closedBall (0:Vel d) R) from measurableSet_closedBall),
    bulk,tail2,offBall,tailFn,lintegral_indicator (tailMeasSet R)]
  simp [closedBall,compl_setOf]

theorem volBall_twice {s : ℝ} (d : ℕ) (hs : 0 < s) :
    volBall d (2*s) = 2^d*volBall d s := by
  rw [volBall,volBall,Measure.addHaar_closedBall _ _ (by positivity),
    Measure.addHaar_closedBall _ _ hs.le]
  simp only [Vel,finrank_euclideanSpace_fin,mul_pow,ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^d),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,mul_assoc]

lemma cancel_finite {a b c : ℝ≥0∞} (ha : 0 < a) (ha' : a ≠ ⊤) (h : a*b ≤ a*c) :
    b ≤ c := by
  have hh := mul_le_mul_of_nonneg_left h (zero_le a⁻¹)
  rwa [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel ha.ne' ha',one_mul,one_mul] at hh

theorem bulk_bound {u : Vel d → ℝ} {s a R e : ℝ} (hu : SqInt u) (hs : 0 < s) (ha : 0 < a)
    (hh : ∀ h, ‖h‖ ≤ 2*s → mass2 (slide h u-u) ≤ e)
    (hm : ∀ x ∈ closedBall (0:Vel d) R, ∃ y, x ∈ ball y s ∧ |localMean s u y| ≤ ballVol d s * √a / 2) :
    bulk R u ≤ 2 * 2^d * ENNReal.ofReal e + volBall d R * ENNReal.ofReal a := by
  have hp : ∀ᵐ x ∂volume.restrict (closedBall (0:Vel d) R),
      volBall d s * ENNReal.ofReal ((u x)^2) ≤
      2*oscillation u s x + volBall d s * ENNReal.ofReal a := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    obtain ⟨y,hy,hb⟩ := hm x hx
    exact small_local hu hs ha hy hb
  have hi := lintegral_mono_ae hp
  rw [lintegral_const_mul' _ _ (volBall_fin _ _),lintegral_add_right _ measurable_const,
    lintegral_const_mul' _ _ (by finiteness : (2:ℝ≥0∞) ≠ ⊤),setLIntegral_const] at hi
  apply cancel_finite (volBall_pos d hs) (volBall_fin d s)
  have ht := (setLIntegral_le_lintegral (closedBall (0:Vel d) R) (oscillation u s)).trans
    (oscillation_total hu hh)
  refine hi.trans ((add_le_add (mul_le_mul_of_nonneg_left ht (zero_le _)) le_rfl).trans ?_)
  rw [volBall_twice _ hs]
  change 2 * _ + _ * volBall d R ≤ _
  exact le_of_eq (by ring)

end P23081.V3

