import PickPoisson
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d : ℝ} {P : Measure Cloud}

theorem orderedDominated {u : GasTuple s → ℝ} (hm : Measurable u)
    (hn : ∀ x, 0 ≤ u x) (hi : Integrable u)
    (hb : orderedMeasure P d s ≤ densityLaw volume u) :
    ∃ p : GasTuple s → ℝ, OrderedDensity P d p ∧ Measurable p ∧ ∀ x, p x ≤ u x := by
  let μ := densityLaw volume u
  let ν := orderedMeasure P d s
  haveI : IsFiniteMeasure μ := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_ne_top)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hb
  have ha : ν ≪ μ := Measure.absolutelyContinuous_of_le hb
  let r := fun x => min (ν.rnDeriv μ x).toReal 1
  have hr : Measurable r := (Measure.measurable_rnDeriv ν μ).ennreal_toReal.min measurable_const
  have hrn (x) : 0 ≤ r x := le_min ENNReal.toReal_nonneg zero_le_one
  have hb' (x) : u x*r x ≤ u x := mul_le_of_le_one_right (hn x) (min_le_right _ _)
  have he : μ.withDensity (fun x => ENNReal.ofReal (r x)) = ν := by
    refine Eq.trans (withDensity_congr_ae ?_) (Measure.withDensity_rnDeriv_eq ν μ ha)
    filter_upwards [(Measure.rnDeriv_le_one_iff_le ha).mpr hb] with x hx
    change ν.rnDeriv μ x ≤ 1 at hx
    have ht : (ν.rnDeriv μ x).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
    exact (congrArg ENNReal.ofReal (min_eq_left ht)).trans
      (ENNReal.ofReal_toReal (ne_of_lt (hx.trans_lt ENNReal.one_lt_top)))
  refine ⟨fun x => u x*r x,⟨fun x => mul_nonneg (hn x) (hrn x),?_,?_⟩,hm.mul hr,hb'⟩
  · apply hi.mono' (hm.mul hr).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn x) (hrn x))]
      exact hb' x
  refine he.symm.trans ?_
  unfold μ densityLaw
  rw [← withDensity_mul _ hm.ennreal_ofReal hr.ennreal_ofReal]
  exact withDensity_congr_ae (Eventually.of_forall fun x => (ENNReal.ofReal_mul (hn x)).symm)

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}
theorem CloudWindow.initialOrderedDensity (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (s : ℕ) :
    ∃ p : GasTuple s → ℝ, OrderedDensity (initialEnsemble h e d) d p ∧ Measurable p ∧
      ∀ x, p x ≤ restrictedProduct f 0 d x := by
  have ht : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  haveI := hw.prepared hp
  refine orderedDominated ((hw.tupleMeas s 0).indicator (permittedMeas d s))
    (indicator_nonneg (fun x _ => (hw.tuplePositive ht x).le))
    ((hw.tupleInt ht s).indicator (permittedMeas d s)) ?_
  refine (initialOrderedBound (preparation (perturb h e)) hd s).trans ?_
  rw [← hw.initialLaw hp,hw.tupleLaw ht]
  change (densityLaw volume (tupleDensity f 0 : GasTuple s → ℝ)).restrict (permitted d s) ≤ _
  apply le_of_eq
  ext E hE
  rw [Measure.restrict_apply hE,densityLaw,densityLaw,withDensity_apply _ hE,
    withDensity_apply _ (hE.inter (permittedMeas d s))]
  rw [inter_comm,← Measure.restrict_restrict (permittedMeas d s),← lintegral_indicator (permittedMeas d s)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ permitted d s <;> simp [hx,restrictedProduct]
end P23081
