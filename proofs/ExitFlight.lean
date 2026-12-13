import RegularPath
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {N : ℕ} {d : ℝ} {x v w : Fin N → R3} {i j : Fin N} {n : R3}

def Outgoing (d : ℝ) (x v : Fin N → R3) : Prop :=
  ∀ i j, i ≠ j → d < ‖x i-x j‖ ∨
    (d = ‖x i-x j‖ ∧ 0 < inner ℝ (v i-v j) (x i-x j))

theorem BinaryHit.outgoing (h : BinaryHit d x v w i j n) (hd : 0 < d) :
    Outgoing d x w := by
  have hr := h.reflection
  obtain ⟨_,hn,hx,hi,_,_,_,hs⟩ := h
  have he : d = ‖x i-x j‖ := by rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos hd,hn,mul_one]
  have hp : 0 < inner ℝ (w i-w j) (x i-x j) := by
    rw [hx,real_inner_smul_right,hr]
    exact mul_pos hd (neg_pos.mpr hi)
  intro a b hab
  by_cases h₁ : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := h₁; exact Or.inr ⟨he,hp⟩
  by_cases h₂ : a = j ∧ b = i
  · obtain ⟨rfl,rfl⟩ := h₂
    right
    rw [norm_sub_rev,← neg_sub (w b) (w a),← neg_sub (x b) (x a),inner_neg_left,
      inner_neg_right,neg_neg]
    exact ⟨he,hp⟩
  exact Or.inl (hs a b hab h₁ h₂)

theorem pairExit (x v : Fin N → R3) (i j : Fin N)
    (hp : 0 < inner ℝ (v i-v j) (x i-x j)) {u : ℝ} (hu : 0 < u) :
    ‖x i-x j‖ < ‖drift x v u i-drift x v u j‖ := by
  have he : drift x v u i-drift x v u j = (x i-x j)+u • (v i-v j) := by
    unfold drift; module
  rw [he]
  have hh := norm_add_sq_real (x i-x j) (u • (v i-v j))
  rw [real_inner_smul_right,real_inner_comm] at hh
  nlinarith [mul_pos hu hp,sq_nonneg ‖u • (v i-v j)‖,norm_nonneg (x i-x j),
    norm_nonneg (x i-x j+u • (v i-v j))]

theorem Outgoing.clear (h : Outgoing d x v) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), drift x v u ∈ allowed d N := by
  change ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → d < ‖drift x v u i-drift x v u j‖
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => False.elim (h hij)
  rcases h i j hij with hs | ⟨he,hp⟩
  · have hc : Continuous (fun u => ‖drift x v u i-drift x v u j‖) := by unfold drift; fun_prop
    have hh := (hc.tendsto 0).eventually (lt_mem_nhds (show d < ‖drift x v 0 i-drift x v 0 j‖ by
      simpa [drift] using hs))
    exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ hu _ => hu
  exact (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).mono fun _ hu _ => he.trans_lt (pairExit x v i j hp hu)
end P23081
