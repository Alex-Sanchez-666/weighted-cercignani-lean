import LogTest
open MeasureTheory Real Set Filter
namespace P23081
variable {X : Type*} [MeasurableSpace X] {μ P : Measure X}
noncomputable def tiltRef (μ : Measure X) (s : X → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (exp (s x)))
noncomputable def infoIntegral (P R : Measure X) := ∫ x, logRN P R x ∂P

theorem tiltLog {w : X → ENNReal} {s : X → ℝ} (hw : Measurable w) (hs : Measurable s)
    (hp : P = μ.withDensity w) [IsFiniteMeasure P] [SigmaFinite (tiltRef μ s)] :
    logRN P (tiltRef μ s) =ᵐ[P] fun x => log (w x).toReal - s x := by
  let u := fun x => ENNReal.ofReal (exp (s x))
  let v := fun x => ENNReal.ofReal (exp (-s x))*w x
  have hu : Measurable u := hs.exp.ennreal_ofReal
  have hv : Measurable v := hs.neg.exp.ennreal_ofReal.mul hw
  have he : P = (tiltRef μ s).withDensity v := by
    change P = (μ.withDensity u).withDensity v
    rw [← withDensity_mul μ hu hv,hp]
    congr 1
    funext x
    simp only [Pi.mul_apply,u,v,← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_add,add_neg_cancel,exp_zero,ENNReal.ofReal_one,one_mul]
  have ha : P ≪ tiltRef μ s := by rw [he]; exact withDensity_absolutelyContinuous _ _
  have hr : P.rnDeriv (tiltRef μ s) =ᵐ[P] v := by
    apply ha.ae_eq
    rw [he]
    exact Measure.rnDeriv_withDensity _ hv
  have hn : ∀ᵐ x ∂P, w x ≠ 0 := by
    rw [hp,ae_withDensity_iff hw]
    exact Eventually.of_forall fun _ h => h
  have hf : ∀ᵐ x ∂P, w x < ⊤ := by
    have hb : P ≪ μ := by rw [hp]; exact withDensity_absolutelyContinuous _ _
    apply hb.ae_le
    have hi : ∫⁻ x, w x ∂μ ≠ ⊤ := by
      have hfin := measure_ne_top P univ
      rw [hp,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hfin
      exact hfin
    exact ae_lt_top hw hi
  filter_upwards [hr,hn,hf] with x hx h1 h2
  rw [logRN,hx]
  simp only [v,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,
    log_mul (exp_pos _).ne' (ENNReal.toReal_pos h1 h2.ne).ne',log_exp]
  ring

theorem tiltInfo {w : X → ENNReal} {s : X → ℝ} (hw : Measurable w) (hs : Measurable s)
    (hp : P = μ.withDensity w) [IsFiniteMeasure P] [SigmaFinite (tiltRef μ s)]
    (hi : Integrable (fun x => log (w x).toReal) P) (hj : Integrable s P) :
    Integrable (logRN P (tiltRef μ s)) P ∧
    infoIntegral P (tiltRef μ s) = (∫ x, log (w x).toReal ∂P) - ∫ x, s x ∂P := by
  have he := tiltLog hw hs hp
  exact ⟨(hi.sub hj).congr he.symm,(integral_congr_ae he).trans (integral_sub hi hj)⟩
end P23081
