import ReviewFlow
open MeasureTheory Real Set Filter Topology InformationTheory
open scoped ContDiff
namespace P23081
variable {h : R3 → ℝ} {e B d : ℝ}

noncomputable def kineticInitial (h : R3 → ℝ) (e : ℝ) :=
  ∫ z : GasState, initialCloud h e z.1 z.2 * log (initialCloud h e z.1 z.2 / freeCloud 0 z.1 z.2)

theorem referenceEnsemble (h : R3 → ℝ) (d : ℝ) :
    initialEnsemble h 0 d = initialLaw d maxwellLaw := by
  simp [initialEnsemble,initialLaw,preparation,perturb]

theorem perturbMassZero (hp : GasProfile h) (e : ℝ) :
    (∫ x, M x*(perturb h e x-1)) = 0 := by
  simp_rw [show ∀ x, M x * (perturb h e x-1) = e * (M x * h x) by intro x; unfold perturb; ring]
  rw [integral_const_mul,hp.mass,mul_zero]

theorem kineticInitialEq (hp : GasProfile h) (hb : 0 < B) (hh : ∀ x, |h x| ≤ B)
    (he : 0 < e) (ht : e*B ≤ 1/2) :
    kineticInitial h e = E 0 (perturb h e) := by
  have hr := smallRatio hp.smooth hp.compact hb hh he ht
  have hu := splitRaw hr 0
  simp only [rpow_zero,mul_one,perturbMassZero hp,zero_add] at hu
  rw [← hu]
  have hx (z : GasState) : initialCloud h e z.1 z.2 * log (initialCloud h e z.1 z.2 /
      freeCloud 0 z.1 z.2) = M z.1*(M z.2*(perturb h e z.2*log (perturb h e z.2))) := by
    rw [initialCloud,mul_div_cancel_left₀ _ (freePositive _ _ _).ne']
    simp only [freeCloud,zero_smul,sub_zero]
    ring
  unfold kineticInitial raw
  simp_rw [hx,rpow_zero,mul_one]
  rw [Measure.volume_eq_prod,integral_prod_mul M (fun v => M v*(perturb h e v*log (perturb h e v))),maxwellMass,one_mul]
end P23081
