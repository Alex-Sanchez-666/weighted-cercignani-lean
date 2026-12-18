import BeltEnergy
import BeltDecay
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def BeltStable (d : ℕ) (H₀ Γ : ℝ) :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (γ ν : ℝ) (f : Density d) (D : ℝ≥0∞),
    BeltData H₀ Γ γ ν f D → baseH f ≤ C * D

variable {H₀ Γ : ℝ}

lemma belt_counter (hx : ¬ BeltStable d H₀ Γ) (n : ℕ) :
    ∃ γ ν, ∃ f : Density d, ∃ D, BeltData H₀ Γ γ ν f D ∧
      0 < baseH f ∧ D ≤ stepFee n * baseH f := by
  unfold BeltStable at hx
  push Not at hx
  obtain ⟨γ,ν,f,D,hf,hg⟩ := hx (stepFee n)⁻¹ (ENNReal.inv_ne_top.mpr (stepFee_pos n).ne')
  refine ⟨γ,ν,f,D,hf,lt_of_le_of_lt (zero_le _) hg,?_⟩
  have h := mul_le_mul_of_nonneg_left hg.le (zero_le (stepFee n))
  rwa [← mul_assoc, ENNReal.mul_inv_cancel (stepFee_pos n).ne'
    (by unfold stepFee; finiteness),one_mul] at h

theorem belt_stable (d : ℕ) (H₀ Γ : ℝ) : BeltStable d H₀ Γ := by
  by_contra hx
  choose g v f J a hp hd using belt_counter hx
  have hg (n) := (a n).gas
  haveI : NeZero d := ⟨by have := (hg 0).dim; omega⟩
  choose t ht he using fun n => normalize_exists (hg n) (hp n)
  have hl (n) : J n ≤ baseH (f n) :=
    (hd n).trans (mul_le_of_le_one_left (zero_le _) (stepFee_one n))
  have hd' : Tendsto J atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.mul_const stepFee_decay (Or.inr (by finiteness : (2:ℝ≥0∞) ≠ ⊤))
    rw [zero_mul] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le _)
      (fun n => (hd n).trans (mul_le_mul_of_nonneg_left
        ((baseH_le _).trans (hg n).deviation_bound) (zero_le _)))
  have hz := base_tendsto hg (gas_converges hg (belt_energy a hl hd') (belt_close a hd'))
  have hk := belt_tight a ht he hl
  exact perturb_contradiction hg ht he (belt_normal a ht he hz hd hk) hk (belt_decay a ht he hl hz)

theorem belt_weighted (hd : 2 ≤ d) (H₀ Γ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {γ ν : ℝ} {f : Density d} {D : ℝ≥0∞},
      BeltData H₀ Γ γ ν f D → normCost f (wt (power (γ+ν))) ≤ C * D := by
  obtain ⟨N,hN⟩ := exists_nat_ge (Γ+2)
  obtain ⟨A,hA,ha⟩ := belt_stable d H₀ Γ
  obtain ⟨C,hC,hc⟩ := belt_tail hd N
  refine ⟨C*(1+A),by finiteness,?_⟩
  intro γ ν f D a
  have hh : γ+ν ∈ Icc 0 (N:ℝ) :=
    ⟨by linarith [a.hard],(add_le_add a.range.2 a.angle.2).trans hN⟩
  refine (hc a.bound a.gas a.angle.2 hh le_rfl).trans
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (ha γ ν f D a)) (zero_le _)).trans ?_)
  rw [mul_assoc C (1+A),add_mul,one_mul]

end P23081.V3

