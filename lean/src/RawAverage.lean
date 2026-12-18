import AverageDraw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

lemma raw_average (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) (hd : 0 < δ) (hs : 1 ≤ s)
    {F : Cloud → Cloud} (hf : Measurable F) (hn : ∀ᵐ z ∂initialEnsemble h e δ, (F z).1 = z.1)
    (hr : ∀ᵐ z ∂initialEnsemble h e δ, ParticlePath δ 0 z t (F z))
    {u : GasTuple s → ℝ} (hu : ∀ x, 0 ≤ u x) (hm : Measurable u)
    (he : ordinaryRaw ((initialEnsemble h e δ).map F) s = densityLaw volume u) :
    Integrable (fun x => tupleWeight t x*u x) ∧
    (∫ x, tupleWeight t x*u x) ≤
    (1+excludedCoeff*δ)*(∫ x : GasTuple s, tupleWeight t x*tupleDensity f t x) := by
  obtain _|s := s
  · omega
  have hb := (ordinary_virial hd.le hf hr hn (s+1)).trans (first_average hw hp hd s)
  have hc := excludedPos
  rw [he,densityLaw,lintegral_withDensity_eq_lintegral_mul volume hm.ennreal_ofReal
    (tupleWeightMeas _ t).ennreal_ofReal,← hw.tupleMomentEq hp ht (s+1),
    ← ENNReal.ofReal_mul (by positivity)] at hb
  have hx (x : GasTuple (s+1)) := (Nat.cast_nonneg _).trans (tupleWeightLower x t)
  have he' : ((fun x => ENNReal.ofReal (u x)) * fun x => ENNReal.ofReal (tupleWeight t x)) =
      fun x => ENNReal.ofReal (tupleWeight t x*u x) := by
    funext x
    rw [Pi.mul_apply,mul_comm (tupleWeight t x),ENNReal.ofReal_mul (hu x)]
  rw [he'] at hb
  have hh (x) := mul_nonneg (hx x) (hu x)
  have hi : Integrable (fun x => tupleWeight t x*u x) := by
    simpa only [ENNReal.toReal_ofReal (hh _)] using
      integrable_toReal_of_lintegral_ne_top ((tupleWeightMeas _ t).mul hm).ennreal_ofReal.aemeasurable
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hh)] at hb
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun x => mul_nonneg (hx x) (hw.tuplePositive ht x).le))).mp hb⟩

end P23081.V3

