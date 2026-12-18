import SamplingTheorem
import CloudTheorem
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

theorem referenceWindow (hp : GasProfile h) (ht : GasTime T) :
    ∃ B, CloudWindow h T 0 1 B freeCloud := by
  have he : ∀ v, |(0:ℝ)*h v| ≤ 1/2 := by simp
  have hm : GasMild h 0 T freeCloud := by
    refine ⟨freeControl,fun _ _ _ _ => (freePositive _ _ _).le,?_⟩
    intro t _ x v
    simpa only [initialCloud,perturb,zero_mul,add_zero,mul_one] using freeMild t x v
  obtain ⟨K,hK⟩ := hp.compact.exists_bound_of_continuous hp.smooth.continuous
  refine ⟨cloudConst*K/√T,ht,he,hm,?_,?_,fun _ ht' => hm.gaussianLower ht he ht',?_,?_⟩
  · intro t _ x v
    simp
  · intro t ht' x v
    have hu := freeBound t ht' x v
    have hv := hK v
    rw [Real.norm_eq_abs] at hv
    simp only [sub_self,div_zero,zero_sub,abs_neg,abs_mul,div_mul_cancel₀ _
      (sqrt_pos.mpr ht.pos).ne']
    exact (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)).trans_eq (by ring)
  · intro t _ a _
    simp [signal]
  intro t _ q _
  simp [movingEntropy,signal,div_self (freePositive _ _ _).ne']

theorem uniformReference (hp : GasProfile h) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ T ∈ Ioc 0 U, GasTime T → PhysicalPower freeCloud T d := by
  obtain ⟨a,l,U,ha,hm,hl,hu,hr⟩ := powerParameters
  refine ⟨U,hu.1,?_⟩
  filter_upwards [diameterRoom l ha.1] with d hd
  intro T hT ht
  obtain ⟨B,hw⟩ := referenceWindow hp ht
  exact hw.physicalPower hp (fun v => by simpa [perturb] using hl.1.le)
    (hT.2.trans hu.2) ⟨hl.1.le,hl.2⟩
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hT.2 spatialSlopePos.le)).trans hr)
    ha hm hd.1 hd.2.1 hd.2.2
end P23081
