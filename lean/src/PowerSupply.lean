import PowerPackets
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

structure OrdinarySupply (g : Vel d → ℝ) (e : ℝ) (n : ℕ) (K J A : ℝ) : Prop where
  pop : Population g e
  data : PacketData g 0 n K
  cold : ∀ t, 1 ≤ t → t ≤ 2 → PacketData (d:=d) (cool t) 0 n K
  flat : FlatLoss g J
  jpos : 0 < J
  cover : ∀ t, 1 ≤ t → t ≤ 2 → ∀ x, cool t x ≤ A * g x
  apos : 0 < A

theorem power_supply (d n : ℕ) :
    ∃ (g : Vel d → ℝ) (e K J A : ℝ), OrdinarySupply g e n K J A := by
  let m := n + (2+(d+1))
  let g := algebraic (d:=d) m
  let a := (∫ x, g x)⁻¹
  have ht : Decays g 0 (2+(d+1)) 1 :=
    (algebraic_decay d m).weaken (fun x => (algebraic_pos _ x).le) (Nat.le_add_left _ _) le_rfl
  obtain ⟨ha,e,hp⟩ := population_unit ht (algebraic_cont m) (algebraic_pos _)
    (fun x => by simp [g,algebraic])
  have hg := (power_packet (show n ≤ m from Nat.le_add_right _ _) d).enlarge ha
  obtain ⟨K,hk,hk'⟩ := cold_packets d n
  obtain ⟨C,hc,hc'⟩ := cold_decay d m
  refine ⟨unitize g,e,_,m,C/a,hp,hg.weaken (le_max_left _ K),
    fun t h₁ h₂ => (hk' t h₁ h₂).weaken (le_max_right _ _),
    (flat_power d m).scaled ha,?_,?_,div_pos hc ha⟩
  · exact_mod_cast (show 0 < m by unfold m; omega)
  intro t h₁ h₂ x
  change cool t x ≤ C/a * (a * algebraic m x)
  rw [← mul_assoc,div_mul_cancel₀ _ ha.ne',algebraic,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),mul_comm]
  simpa using hc' t h₁ h₂ x

variable {g : Vel d → ℝ} {e K J A τ a t R : ℝ} {n : ℕ}

lemma OrdinarySupply.bg_range (h : OrdinarySupply g e n K J A) (b : Balanced d e R τ a t)
    (x : Vel d) :
    τ*g x ≤ background g τ a t x ∧ background g τ a t x ≤ (A+1)*g x := by
  have hi := mul_pos b.cold_pos (cool_pos (zero_lt_one.trans_le b.low) x)
  have hj := (mul_le_of_le_one_left (cool_pos (zero_lt_one.trans_le b.low) x).le b.cold_le).trans
    (h.cover t b.low b.high x)
  have hk := mul_le_of_le_one_left (h.pop.pos x) b.tail_le
  simp only [background,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> linarith

end P23081.V3

