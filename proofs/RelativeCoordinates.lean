import Hemisphere
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def splitPair (c u : R3) := (c+(1/2:ℝ) • u,c-(1/2:ℝ) • u)
noncomputable def endpoints (c u v : R3) : PairState := (splitPair c u,splitPair c v)

theorem relativeVolume {F : R3 × R3 → ENNReal} (hm : Measurable F) :
    (∫⁻ p, F p ∂(volume : Measure R3).prod volume) =
      ∫⁻ c, ∫⁻ u, F (splitPair c u) := by
  have he (w : R3) : (∫⁻ v, F (v,w)) = ∫⁻ u, F (u+w,w) :=
    (lintegral_add_right_eq_self (fun v => F (v,w)) w).symm
  have ht (u : R3) : (∫⁻ w, F (u+w,w)) = ∫⁻ c, F (splitPair c u) := by
    rw [← lintegral_sub_right_eq_self (fun w => F (u+w,w)) ((1/2:ℝ) • u)]
    apply lintegral_congr
    intro c
    unfold splitPair
    rw [show u+(c-(1/2:ℝ) • u) = c+(1/2:ℝ) • u by module]
  rw [lintegral_prod_symm _ hm.aemeasurable]
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := fun w u => F (u+w,w)) (by unfold Function.uncurry; fun_prop)]
  simp_rw [ht]
  exact lintegral_lintegral_swap (f := fun u c => F (splitPair c u)) (by
    unfold Function.uncurry splitPair
    fun_prop)

theorem splitDiff (c u : R3) : (splitPair c u).1 - (splitPair c u).2 = u := by
  simp only [splitPair]
  module

theorem splitCollision (c u : R3) (a : ℝ × ℝ) :
    pairMap (splitPair c u,a) = endpoints c u (outgoing u a.1 a.2) := by
  simp only [pairMap,endpoints,jump,splitDiff,shift]
  congr 2 <;> simp only [splitPair] <;> module

noncomputable def angularTest (F : PairState → ENNReal) (p : R3 × R3) :=
  ∫⁻ a, ENNReal.ofReal (hardWeight (p,a))*F (pairMap (p,a)) ∂angles

theorem angularTestMeas {F : PairState → ENNReal} (hm : Measurable F) :
    Measurable (angularTest F) :=
  Measurable.lintegral_prod_right (hardWeightMeas.ennreal_ofReal.mul (hm.comp pairMapMeas))

theorem pairRelative {F : PairState → ENNReal} (hm : Measurable F) :
    (∫⁻ p, F p ∂pairLaw) = ∫⁻ c, ∫⁻ u, angularTest F (splitPair c u) := by
  have hh : Measurable (fun z => F (pairMap z)) := hm.comp pairMapMeas
  rw [pairLaw,lintegral_map hm pairMapMeas,densityLaw,
    lintegral_withDensity_eq_lintegral_mul _ hardWeightMeas.ennreal_ofReal hh,base]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ (hardWeightMeas.ennreal_ofReal.mul hh).aemeasurable]
  exact relativeVolume (angularTestMeas hm)
end P23081
