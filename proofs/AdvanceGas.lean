import FirstContact
open MeasureTheory Real Set Filter
namespace P23081
variable {N : ℕ} {d s T : ℝ} {x v : Fin N → R3}

def SingularContact (d : ℝ) (x v : Fin N → R3) : Prop :=
  ∃ i j, i ≠ j ∧ d = ‖x i-x j‖ ∧
    (inner ℝ (v i-v j) (x i-x j) = 0 ∨
      ∃ a b, a ≠ b ∧ ¬ (a = i ∧ b = j) ∧ ¬ (a = j ∧ b = i) ∧ d = ‖x a-x b‖)

theorem resolveContact (hd : 0 < d) (hc : ClosedGas d x) (hn : x ∉ allowed d N)
    (hi : ∀ i j, i ≠ j → d = ‖x i-x j‖ → inner ℝ (v i-v j) (x i-x j) ≤ 0) :
    SingularContact d x v ∨ ∃ w i j n, BinaryHit d x v w i j n := by
  change ¬ ∀ i j, i ≠ j → d < ‖x i-x j‖ at hn
  push_neg at hn
  obtain ⟨i,j,hij,hle⟩ := hn
  have he := le_antisymm (hc i j hij) hle
  by_cases hs : SingularContact d x v
  · exact Or.inl hs
  have hp := lt_of_le_of_ne (hi i j hij he) (fun h => hs ⟨i,j,hij,he,Or.inl h⟩)
  let n := d⁻¹ • (x i-x j)
  have hu : ‖n‖ = 1 := by
    unfold n; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),← he,inv_mul_cancel₀ hd.ne']
  have hx : x i-x j = d • n := by unfold n; rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  refine Or.inr ⟨bounce v i j n,i,j,n,hij,hu,hx,?_,by simp [bounce],by simp [bounce,hij.symm],?_,?_⟩
  · unfold n
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hd) hp
  · intro k hk hl; simp [bounce,hk,hl]
  intro a b hab ha hb
  exact lt_of_le_of_ne (hc a b hab) (fun h => hs ⟨i,j,hij,he,Or.inr ⟨a,b,hab,ha,hb,h⟩⟩)

theorem Outgoing.advance (h : Outgoing d x v) (hd : 0 < d) (ht : s < T) :
    (∃ y, RegularPath d s x v T y v) ∨
    ∃ t ∈ Ioo s T, ∃ y, y = drift x v (t-s) ∧ (∀ u ∈ Ioo 0 (t-s), drift x v u ∈ allowed d N) ∧ RegularPath d s x v t y v ∧
      (SingularContact d y v ∨ ∃ w i j n, BinaryHit d y v w i j n ∧
        RegularPath d s x v t y w ∧ Outgoing d y w) := by
  obtain ⟨a,ha,clear,last⟩ := h.firstFlight (sub_pos.mpr ht)
  have safe := flightClosure ha.1 clear
  by_cases he : a = T-s
  · subst a; exact Or.inl ⟨_,.flight x v ht.le safe clear⟩
  have hr : RegularPath d s x v (s+a) (drift x v a) v := by
    have hh := RegularPath.flight (d := d) x v (show s ≤ s+a by linarith [ha.1])
    simp only [add_sub_cancel_left] at hh
    exact hh safe clear
  refine Or.inr ⟨s+a,⟨by linarith [ha.1],by linarith [lt_of_le_of_ne ha.2 he]⟩,drift x v a,by rw [add_sub_cancel_left],by rwa [add_sub_cancel_left],hr,?_⟩
  rcases resolveContact hd (safe a ⟨ha.1.le,le_rfl⟩) (last.resolve_left he)
    (fun _ _ hij eq => contactSign ha.1 clear hij eq) with hs | ⟨w,i,j,n,hb⟩
  · exact Or.inl hs
  exact Or.inr ⟨w,i,j,n,hb,.trans hr (.hit hb),hb.outgoing hd⟩
end P23081
