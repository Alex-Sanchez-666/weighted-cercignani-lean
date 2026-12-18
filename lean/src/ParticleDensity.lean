import CountDecomposition
import OrdinaryTV
open MeasureTheory InformationTheory Set Filter Real
namespace P23081
noncomputable def cloudProduct (g : GasState → ℝ) (z : Cloud) :=
  ∏ i : Fin z.1, g (z.2.1 i,z.2.2 i)

variable {g b : GasState → ℝ}

theorem cloudProductMeas (hg : Measurable g) : Measurable (cloudProduct g) := by
  apply cloudMeas
  intro n
  change Measurable (fun z : Sector n => ∏ i, g (z.1 i,z.2 i))
  apply Finset.measurable_prod
  intro i _
  exact hg.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))

theorem cloudProductNonneg (hg : ∀ x, 0 ≤ g x) (z : Cloud) : 0 ≤ cloudProduct g z :=
  Finset.prod_nonneg fun _ _ => hg _

theorem independentDensity (A : Measure ℕ) (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable g) :
    independentCloud A (profileLaw g) = densityLaw (independentCloud A volume) (cloudProduct g) := by
  unfold independentCloud densityLaw
  rw [withDensity_sum]
  congr 1
  funext n
  rw [withDensity_smul_measure,iidLaw hn hi]
  congr 1
  ext E hE
  rw [withDensity_apply _ hE,setLIntegral_map hE (cloudProductMeas hg).ennreal_ofReal
    (packSectorMeas n),Measure.map_apply (packSectorMeas n) hE,densityLaw,
    withDensity_apply _ ((packSectorMeas n) hE)]
  rfl

theorem independentRatio (A : Measure ℕ) (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable g) (hb : Measurable b) (hp : ∀ x, 0 < b x) (hj : Integrable b) :
    independentCloud A (profileLaw g) =
      densityLaw (independentCloud A (profileLaw b)) (cloudProduct (g/b)) := by
  rw [independentDensity A hg hn hi,independentDensity A hb (fun x => (hp x).le) hj]
  unfold densityLaw
  rw [← withDensity_mul _ (cloudProductMeas hb).ennreal_ofReal
    (cloudProductMeas (g := g/b) (hg.div hb)).ennreal_ofReal]
  congr 1
  funext z
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (cloudProductNonneg (fun x => (hp x).le) z)]
  unfold cloudProduct
  rw [← Finset.prod_mul_distrib]
  apply congrArg ENNReal.ofReal
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.div_apply,mul_div_cancel₀ _ (hp _).ne']
end P23081
