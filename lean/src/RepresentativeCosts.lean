import NullCollision
import LandauValue
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {f g : Density d}

lemma phase_ae (h : f =ᵐ[volume] g) :
    ∀ᵐ p : Phase d, f p.1 = g p.1 ∧ f p.2 = g p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

theorem diss_congr_ae [NeZero d] (h : f =ᵐ[volume] g) (B : Kernel) : diss B f = diss B g := by
  have hp := outgoing_ae (phase_ae h)
  unfold diss
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [h,hp] with v hv hp
  refine lintegral_congr_ae ?_
  filter_upwards [h,hp] with w hw hp
  refine lintegral_congr_ae ?_
  filter_upwards [hp] with σ hσ
  simp only [after] at hσ
  rw [hv,hw,hσ.1,hσ.2]

lemma land_ae (h : f =ᵐ[volume] g) {H : LandField d} (hr : LandRep (rootPair f) H) :
    LandRep (rootPair g) H := by
  refine ⟨hr.meas,hr.loc,hr.diag,hr.skew,?_⟩
  intro i j φ h₁ h₂ h₃
  rw [← hr.weak i j φ h₁ h₂ h₃]
  refine integral_congr_ae ?_
  filter_upwards [phase_ae h] with z hz
  simp only [rootPair,hz.1,hz.2]

theorem landau_congr_ae (h : f =ᵐ[volume] g) (γ : ℝ) : landau γ f = landau γ g := by
  have he : ∀ H, LandRep (rootPair f) H = LandRep (rootPair g) H :=
    fun H => propext ⟨land_ae h,land_ae h.symm⟩
  unfold landau
  simp_rw [he]

lemma entropy_congr_ae (h : f =ᵐ[volume] g) (W : ℝ → ℝ) :
    entropy W f = entropy W g := by
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

lemma moment_congr_ae (h : f =ᵐ[volume] g) (a η : ℝ) :
    moment a η f = moment a η g := by
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

end P23081.V3

