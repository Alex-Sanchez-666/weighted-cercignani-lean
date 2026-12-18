import ChainSigns
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {N : ℕ} {d T : ℝ} {z : ℕ → GasFrame N}

theorem BinaryHit.errorRise {x v w : Fin N → R3} {i j : Fin N} {n : R3}
    (h : BinaryHit d x v w i j n) (V : Fin N → R3) (hs : inner ℝ (V i-V j) n ≤ 0) :
    (∑ k, ‖v k-V k‖^2) ≤ ∑ k, ‖w k-V k‖^2 := by
  obtain ⟨hij,hn,_,hi,ha,hb,hc,_⟩ := h
  apply twoChanges _ _ i j hij
  · intro k hk hl; rw [hc k hk hl]
  have he := virialEnergy (v i) (v j) n hn
  dsimp only at he
  rw [ha,hb,kick]
  simp only [norm_sub_sq_real (v i) (V i),norm_sub_sq_real (v j) (V j),
    norm_sub_sq_real (v i - _) (V i),norm_sub_sq_real (v j + _) (V j),
    inner_sub_left (v i) (_ • n),inner_add_left (v j),real_inner_smul_left]
  rw [inner_sub_left,real_inner_comm n (V i),real_inner_comm n (V j)] at hs
  linarith [mul_nonneg_of_nonpos_of_nonpos hi.le hs]

theorem CollisionChain.impossible (h : CollisionChain d T z) (hd : 0 < d) : False := by
  choose X hx using fun i => cauchySeq_tendsto_of_complete (h.positions i)
  choose V hv using fun i => cauchySeq_tendsto_of_complete (h.velocities hd i)
  let E := fun k => ∑ i, ‖(z k).vel i-V i‖^2
  have he : Tendsto E atTop (𝓝 0) := by
    have ht := tendsto_finset_sum Finset.univ fun i _ =>
      (((hv i).sub (tendsto_const_nhds (x := V i))).norm.pow 2)
    simpa [E] using ht
  have hm : ∀ᶠ k in atTop, E k ≤ E (k+1) := by
    filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr
      (fun j => h.lateSign hd hx hv i j))] with k hk
    obtain ⟨i,j,n,hb⟩ := (h.step k).2.2.2
    exact hb.errorRise V (hk i j n hb)
  have hz : ∀ᶠ k in atTop, (z k).vel = V := by
    filter_upwards [risingLimit he hm] with k hk
    funext i
    have hh : ‖(z k).vel i-V i‖^2 ≤ 0 :=
      (Finset.single_le_sum (f := fun j => ‖(z k).vel j-V j‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hk
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg ((z k).vel i-V i)]))
  obtain ⟨k,hk,hl⟩ := (hz.and ((tendsto_add_atTop_nat 1).eventually hz)).exists
  obtain ⟨i,j,n,hb⟩ := (h.step k).2.2.2
  have hr := hb.reflection
  have hi := hb.2.2.2.1
  rw [hk] at hi
  rw [hk,hl] at hr
  linarith

theorem finiteFlight {a : GasFrame N} (hd : 0 < d) (ht : a.time < T)
    (h : Outgoing d a.pos a.vel) : StopsAt d T a := by
  rcases collisionAlternative hd ht h with hs | ⟨z,_,hz⟩
  · exact hs
  exact False.elim ((show CollisionChain d T z from ⟨fun k => (hz k).1,
    fun k => (hz k).2⟩).impossible hd)
end P23081
