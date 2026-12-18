import SpeedTruncation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {m b : ℝ → ℝ}

lemma MinorFactor.scaled (h : MinorFactor m) (hb : Angular d b) :
    AngularFamily d (scaleAngles b m) :=
  hb.scale_angles h.meas (fun _ hr => (h.pos _ hr).1)

lemma MinorFactor.band (h : MinorFactor m) (hb : Angular d b) (γ : ℝ) :
    SeparatedBand d γ (coupled γ (scaleAngles b m)) := by
  obtain ⟨u,I,t,c,ht,ht',hc,hI,hi,hu,hb'⟩ := hb.has_band γ
  refine ⟨u,I,t,ht,ht',hI,hi,hu,?_⟩
  intro δ hδ
  obtain ⟨k,hk,hh⟩ := h.floor _ hδ
  refine ⟨k*c,by positivity,?_⟩
  intro r hr θ hθ
  have hp := hδ.trans_le hr
  have ht := (hi hθ).2
  have he := mul_le_mul (hh r hr) (hb' r hp θ hθ) (by positivity) (h.pos _ hp).1.le
  rw [product,if_pos ht] at he
  rw [coupled,product,scaleAngles,if_pos ht]
  linarith only [he]

lemma MinorFactor.rotation (h : MinorFactor m) (hb : Angular d b) (γ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ Speed.RotationBound d (speedWeight m γ)
      (coupled γ (scaleAngles b m)) C := by
  haveI : NeZero d := ⟨by have := hb.dim; omega⟩
  apply spin_estimate ((h.scaled hb).coupled_meas γ)
    (show Measurable (speedWeight m γ) from
      (measurable_id.pow_const γ).ennreal_ofReal.mul h.meas.ennreal_ofReal)
    (foldB_meas hb.meas) _ hb.uniform_gap
  intro r hr θ
  by_cases ht : θ ∈ front
  · rw [foldB,indicator_of_mem ht,rate,coupled,product,scaleAngles,if_pos ht.2,speedWeight,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (h.pos _ hr).1.le,mul_assoc]
  simp [foldB,ht]

lemma MinorFactor.preserve (h : MinorFactor m) (b : ℝ → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    scaleAngles b m r = b := by
  ext θ
  rw [scaleAngles,h.large r hr,one_mul]
end P23081.V3

