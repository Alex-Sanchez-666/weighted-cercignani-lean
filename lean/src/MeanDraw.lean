import RawDraw
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {s : ℕ} {δ t T e A B θ : ℝ} {h : R3 → ℝ} {f : GasField}
open InformationTheory

def ordinaryMark (s : ℕ) (t : ℝ) (z : Cloud) :=
  ENNReal.ofReal ((z.1.descFactorial s : ℝ)⁻¹ * cloudTupleWeight s t z)

lemma ordinary_mark_meas (s : ℕ) (t : ℝ) : Measurable (ordinaryMark s t) := by
  apply cloudMeas
  intro n
  apply Measurable.ennreal_ofReal
  refine Measurable.const_mul (c := (n.descFactorial s : ℝ)⁻¹) ?_
  refine Finset.measurable_fun_sum (f := fun (i : Fin s ↪ Fin n) (z : Sector n) =>
    tupleWeight t (picked i z)) Finset.univ ?_
  intro i _
  exact (tupleWeightMeas s t).comp (show Measurable (picked i) by unfold picked; fun_prop)

lemma raw_mark_integral (P : Measure Cloud) (s : ℕ) (t : ℝ) :
    (∫⁻ y, ENNReal.ofReal (tupleWeight t y) ∂ordinaryRaw P s) =
      ∫⁻ z, ordinaryMark s t z ∂P := by
  have hm := (tupleWeightMeas s t).ennreal_ofReal
  rw [ordinaryRaw,drawMeasure,Measure.lintegral_bind (drawMeas s).aemeasurable hm.aemeasurable,
    densityLaw,lintegral_withDensity_eq_lintegral_mul P (eligibleMeas s).ennreal_ofReal
      (show Measurable (fun z => ∫⁻ y, ENNReal.ofReal (tupleWeight t y) ∂draw s z) from
        (Measure.measurable_lintegral hm).comp (drawMeas s))]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply]
  rw [draw,lintegral_smul_measure,lintegral_sum_measure,tsum_fintype]
  simp_rw [lintegral_dirac]
  rw [smul_eq_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    (Nat.cast_nonneg _).trans (tupleWeightLower _ t)),← ENNReal.ofReal_mul (by positivity)]
  by_cases hz : s ≤ z.1
  · simp [eligible,hz,ordinaryMark,cloudTupleWeight]
  simp [eligible,hz,ordinaryMark,Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hz)]

lemma ordinary_virial {P : Measure Cloud} {F : Cloud → Cloud}
    (hd : 0 ≤ δ) (hf : Measurable F) (hpath : ∀ᵐ z ∂P, ParticlePath δ 0 z t (F z))
    (hn : ∀ᵐ z ∂P, (F z).1 = z.1) (s : ℕ) :
    (∫⁻ y, ENNReal.ofReal (tupleWeight t y) ∂ordinaryRaw (P.map F) s) ≤
    ∫⁻ z, ordinaryMark s 0 z ∂P := by
  rw [raw_mark_integral,lintegral_map (ordinary_mark_meas s t) hf]
  apply lintegral_mono_ae
  filter_upwards [hpath,hn] with z hz he
  simp only [ordinaryMark,he]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hz.tupleVirial hd s) (by positivity))

end P23081.V3

