import InverseGas
import TableProfiles
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {b P Q : ℝ → ℝ} {γ H₀ D₀ : ℝ}

lemma reciprocal_cost (h : ∀ᶠ s in atTop, 1 ≤ P s) :
    Comparable (remaining P) (fun s => (P s)⁻¹) := by
  constructor
  · refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [h] with x hx
    rw [remaining,one_mul,← one_div]
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le hx)
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [h] with x hx
  have hp := zero_lt_one.trans_le hx
  rw [remaining,← one_div,← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
  linarith

lemma Angular.energy_model (ha : Angular d b) (hg : -(d:ℝ) < γ)
    (h₀ : 0 < H₀) (hd : 0 < D₀) (hj : Comparable (J (beta d b)) P)
    (hc : Comparable (ramp (γ-2) P) Q) (hm : MonotoneOn Q (Ici 1))
    (hp : ∀ᶠ s in atTop, 1 ≤ Q s) :
    Comparable (energyCeiling d (product γ b) H₀ D₀) (fun s => (Q s)⁻¹) := by
  have hx : Comparable (H (beta d b)) (H (beta d b)) := ⟨Below.self _,Below.self _⟩
  have hh := (ha.table hx hj γ).2.chain hc
  refine (ha.shell hg h₀ hd).1.chain ((tail_comparison hh ?_
    (hp.mono fun _ h => zero_le_one.trans h) (Or.inl hm)).chain (reciprocal_cost hp))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact div_nonneg ((ha.profiles γ).2.pos (1+x) (by linarith)).le (sq_nonneg _)

lemma log_model {q : ℝ} (hq : 0 ≤ q) :
    MonotoneOn (fun x => log x ^ q) (Ici 1) ∧
    ∀ᶠ x in atTop, 1 ≤ log x ^ q := by
  constructor
  · intro x hx y _ h
    have hp : 1 ≤ x := hx
    exact Real.rpow_le_rpow (Real.log_nonneg hp)
      (Real.log_le_log (zero_lt_one.trans_le hp) h) hq
  filter_upwards [eventually_ge_atTop (exp 1)] with x hx
  exact Real.one_le_rpow (by simpa using Real.log_le_log (exp_pos _) hx) hq

lemma ramp_at_two (P : ℝ → ℝ) : Comparable (ramp (2-2) P) P := by
  apply Comparable.same
  exact Eventually.of_forall fun x => by simp [ramp]

end P23081.V3

