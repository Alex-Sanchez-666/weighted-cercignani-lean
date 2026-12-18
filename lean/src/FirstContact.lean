import ExitFlight
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {N : ℕ} {d T : ℝ} {x v : Fin N → R3}

theorem flightOpen (x v : Fin N → R3) (d : ℝ) :
    IsOpen {u | drift x v u ∈ allowed d N} := by
  change IsOpen {u | ∀ i j, i ≠ j → d < ‖drift x v u i-drift x v u j‖}
  simp only [setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by unfold drift; fun_prop)

theorem flightClosure (hT : 0 < T) (h : ∀ u ∈ Ioo 0 T, drift x v u ∈ allowed d N) :
    ∀ u ∈ Icc 0 T, ClosedGas d (drift x v u) := by
  intro u hu i j hij
  have hc : IsClosed {r | d ≤ ‖drift x v r i-drift x v r j‖} :=
    isClosed_le continuous_const (by unfold drift; fun_prop)
  have he := closure_minimal (s := Ioo 0 T) (fun r hr => (h r hr i j hij).le) hc
  rw [closure_Ioo hT.ne] at he
  exact he hu

theorem Outgoing.firstFlight (h : Outgoing d x v) (hT : 0 < T) :
    ∃ t ∈ Ioc 0 T, (∀ u ∈ Ioo 0 t, drift x v u ∈ allowed d N) ∧
      (t = T ∨ drift x v t ∉ allowed d N) := by
  obtain ⟨a,ha,hc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h.clear
  let S := Icc a T ∩ {u | drift x v u ∈ allowed d N}ᶜ
  have he (u : ℝ) (hu : u ∈ Ioc 0 T) (hn : drift x v u ∉ allowed d N) : u ∈ S :=
    ⟨⟨le_of_not_gt (fun hl => hn (hc ⟨hu.1,hl⟩)),hu.2⟩,hn⟩
  by_cases hs : S.Nonempty
  · obtain ⟨t,ht,hl⟩ := (isCompact_Icc.inter_right (flightOpen x v d).isClosed_compl).exists_isLeast hs
    refine ⟨t,⟨lt_of_lt_of_le ha ht.1.1,ht.1.2⟩,?_,Or.inr ht.2⟩
    intro u hu
    by_contra hn
    exact hu.2.not_ge (hl (he u ⟨hu.1,hu.2.le.trans ht.1.2⟩ hn))
  exact ⟨T,⟨hT,le_rfl⟩,fun u hu => Classical.byContradiction fun hn =>
    hs ⟨u,he u ⟨hu.1,hu.2.le⟩ hn⟩,Or.inl rfl⟩

theorem contactSign (hT : 0 < T) (h : ∀ u ∈ Ioo 0 T, drift x v u ∈ allowed d N)
    {i j : Fin N} (hij : i ≠ j) (he : d = ‖drift x v T i-drift x v T j‖) :
    inner ℝ (v i-v j) (drift x v T i-drift x v T j) ≤ 0 := by
  by_contra! hp
  have hu : drift x v T i - drift x v T j =
      (x i-x j)+T • (v i-v j) := by unfold drift; module
  rw [hu,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hp
  let r := inner ℝ (v i-v j) (x i-x j) + T * ‖v i-v j‖^2
  obtain ⟨a,ha,hb⟩ := exists_between (lt_min hT (div_pos (show 0 < r from hp)
    (show 0 < ‖v i-v j‖^2+1 by positivity)))
  obtain ⟨hat,har⟩ := lt_min_iff.mp hb
  have hh := h (T-a) ⟨by linarith,by linarith⟩ i j hij
  have hg : drift x v (T-a) i - drift x v (T-a) j =
      (drift x v T i-drift x v T j)-a • (v i-v j) := by unfold drift; module
  rw [he,hg] at hh
  have hl := sq_lt_sq' (by linarith [norm_nonneg (drift x v T i-drift x v T j)]) hh
  rw [norm_sub_sq_real _ (a • (v i-v j)),real_inner_smul_right,real_inner_comm,norm_smul,Real.norm_eq_abs,
    abs_of_pos ha,hu,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hl
  have hr := (lt_div_iff₀ (by positivity : 0 < ‖v i-v j‖^2+1)).mp har
  unfold r at hr
  nlinarith [mul_lt_mul_of_pos_left hr ha,mul_pos ha hp]
end P23081
