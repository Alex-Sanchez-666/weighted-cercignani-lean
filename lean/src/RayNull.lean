import ClearVolume
open MeasureTheory Set Filter Polynomial
namespace P23081
variable {N : ℕ}

def RayPoly (f : GasTuple N → ℝ) : Prop :=
  ∀ a b, ∃ p : ℝ[X], ∀ t : ℝ, f (a + t • b) = p.eval t

theorem RayPoly.null {f : GasTuple N → ℝ} (h : RayPoly f) (hc : Continuous f)
    {a : GasTuple N} (ha : f a ≠ 0) :
    ∀ᵐ z ∂sample volume N, f z ≠ 0 := by
  let μ := sample (volume : Measure GasState) N
  haveI : (volume : Measure GasState).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure R3) (volume : Measure R3)
  haveI : μ.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure (fun _ : Fin N => (volume : Measure GasState))
  have hs : MeasurableSet {x : GasTuple N × ℝ | f (a + x.2 • x.1) ≠ 0} :=
    (isClosed_eq (by fun_prop : Continuous (fun x : GasTuple N × ℝ => f (a + x.2 • x.1)))
      continuous_const).isOpen_compl.measurableSet
  have he : ∀ᵐ b ∂μ, ∀ᵐ t : ℝ, f (a + t • b) ≠ 0 := by
    apply Eventually.of_forall
    intro b
    obtain ⟨p,hp⟩ := h a b
    have hn : p ≠ 0 := by
      intro hx
      apply ha
      simpa [hx] using hp 0
    rw [ae_iff]
    apply measure_mono_null _ ((finite_setOf_isRoot hn).measure_zero volume)
    intro t ht
    exact (hp t).symm.trans (not_not.mp ht)
  have ht : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t,ht,hb⟩ := (ht.and ((Measure.ae_ae_comm (μ := μ) (ν := volume)
    (p := fun b t => f (a+t • b) ≠ 0) hs).mp he)).exists
  have hq := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero ht)).comp
    (quasiMeasurePreserving_add_left μ (-a))
  filter_upwards [hq.ae hb] with z hz
  simpa [Function.comp_apply,smul_smul,ht] using hz
end P23081
