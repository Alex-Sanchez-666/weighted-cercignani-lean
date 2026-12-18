import StretchShift
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {B η : ℝ} {n : ℕ}

lemma stretch_cont (B : ℝ) (he : 0 < η) : Continuous (stretched (d:=d) B η) := by
  unfold stretched
  fun_prop (disch:=first | positivity | solve_by_elim)

lemma stretch_packet (hb : 0 < B) (he : 0 < η) (hu : η ≤ 2) :
    Packet (d:=d) (stretched B η) 0 (1+2*B) := by
  refine ⟨(stretch_cont B he).measurable,fun _ => exp_pos _,by linarith,?_⟩
  intro v w z hz
  have ht := (norm_nonneg _).trans hz
  rw [stretched,stretched,← exp_sub,log_exp,sub_zero]
  linarith only [mul_le_mul_of_nonneg_left (stretch_change hz he hu) hb.le,
    show 0 ≤ (1+‖v‖)*(z+z^2) by positivity]

lemma stretch_decay (d n : ℕ) (hb : 0 < B) (he : 0 < η) :
    ∃ C : ℝ, Decays (d:=d) (stretched B η) 0 n C := by
  obtain ⟨C,_,h⟩ := stretch_bound hb he n
  refine ⟨C,?_⟩
  intro v
  rw [sub_zero,stretched]
  apply le_trans _ (h _ (norm_nonneg v))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Real.rpow_le_rpow (norm_nonneg v) (le_max_right _ _) he.le) (by linarith))

structure HotSupply (g : Vel d → ℝ) (e : ℝ) (n : ℕ) (K U B η : ℝ) : Prop where
  pop : Population g e
  data : PacketData g 0 n K
  cold : ∀ t, 1 ≤ t → t ≤ 2 → PacketData (d:=d) (cool t) 0 n K
  formula : g = U • stretched B η
  upos : 0 < U

lemma stretch_supply (d n : ℕ) (hb : 0 < B) (he : 0 < η) (hu : η ≤ 2) :
    ∃ (g : Vel d → ℝ) (e K U : ℝ), HotSupply g e n K U B η := by
  obtain ⟨_,hh⟩ := stretch_decay d (2+(d+1)) hb he
  obtain ⟨ha,e,hp⟩ := population_unit hh (stretch_cont B he)
    (fun _ => exp_pos _) (fun x => by simp [stretched])
  obtain ⟨C,hc⟩ := stretch_decay d n hb he
  have hi := stretch_packet (d:=d) hb he hu
  have ht : PacketData (stretched B η : Vel d → ℝ) 0 n (max (1+2*B) C) :=
    ⟨hi.weaken (le_max_left _ _),hc.weaken (fun _ => (hi.pos _).le) le_rfl (le_max_right _ _)⟩
  obtain ⟨K,_,hk⟩ := cold_packets d n
  exact ⟨_,e,_,_,hp,(ht.enlarge ha).weaken (le_max_left _ K),
    fun t lo up => (hk t lo up).weaken (le_max_right _ _),rfl,ha⟩

end P23081.V3

