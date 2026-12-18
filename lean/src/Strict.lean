import Escape
open MeasureTheory Real Set Filter
open scoped NNReal
namespace P23081

theorem activeAngle (K : Kernel) {p : ℝ × ℝ → Prop} (h : ∀ᵐ a ∂angles, p a) :
    ∃ t ∈ Ioc 0 (π/2), 0 < folded K.b t ∧ ∃ φ, p (t,φ) := by
  unfold angles at h
  have ha := Measure.ae_ae_of_ae_prod h
  by_contra hn
  apply K.active.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [ha,ae_restrict_mem measurableSet_Ioc] with t ht hm
  obtain ⟨φ,_,hφ⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (by linarith [pi_pos])).ne') ht
  have hz : folded K.b t = 0 := by
    apply le_antisymm _ (folded_pos K hm)
    exact not_lt.mp (fun hp => hn ⟨t,hm,hp,φ,hφ⟩)
  simp [hz]

theorem strictQ (K : Kernel) {g : ℝ → ℝ} {L : ℝ≥0} (hl : LipschitzWith L g)
    {R : ℝ} (hr : 0 < R) (hs : ∀ x : R3, R < ‖x‖ → liftG g x = 0)
    (hne : liftG g ≠ 0) :
    0 < Q (boltzmann K).scatter g := by
  let S := (boltzmann K).scatter
  have hn : (0 : Phase → ℝ) ≤ fun z => (Δ S g z)^2/4 := fun z =>
    div_nonneg (sq_nonneg _) (by norm_num)
  apply lt_of_le_of_ne (integral_nonneg hn)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg hn (qInt S hl)).mp he.symm
  have ha : ∀ᵐ z ∂base, ENNReal.ofReal (weight K z) ≠ 0 → (Δ S g z)^2/4 = 0 :=
    (ae_withDensity_iff (weight_meas K).ennreal_ofReal).mp hz
  unfold base angles at ha
  have hb := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha)
  obtain ⟨t,ht,hf,φ,hφ⟩ := activeAngle K hb
  apply hne
  have hg : Continuous (liftG g) := hl.continuous.comp (continuous_const.add continuous_norm)
  apply (hg.ae_eq_iff_eq volume continuous_const).mp
  filter_upwards [Measure.ae_ae_of_ae_prod hφ] with x hx
  obtain ⟨y,hy,he'⟩ := largePartner hx (R+‖x‖+(R+‖x‖)/sin (t/2))
  obtain ⟨hxy,hy',hc,hd⟩ := escape x y ht φ hr hy
  have hw : 0 < weight K ((x,y),(t,φ)) := by
    have hm := Mpos x
    have hm' := Mpos y
    have hu := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    simp only [weight]
    positivity
  have heq := he' (ENNReal.ofReal_pos.mpr hw).ne'
  change (liftG g (x+shift (x-y) t φ) + liftG g (y-shift (x-y) t φ)
    -liftG g x-liftG g y)^2/4 = 0 at heq
  rw [hs _ hc,hs _ hd,hs _ hy'] at heq
  change liftG g x = 0
  nlinarith
end P23081
