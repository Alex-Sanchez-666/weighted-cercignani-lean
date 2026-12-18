import AttachmentHit
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {s : ℕ} {d t : ℝ} {x : GasTuple s} {i : Fin s} {w n : R3}

theorem cleanNormal.localFlight (hn : cleanNormal d x i w n) (hd : 0 < d)
    (hx : x ∈ permitted d s) (hc : attachParticle d x i w n ∈ closedTuple d (s+1)) :
    ∃ a > (0:ℝ), ∀ u ∈ Ioc 0 a,
      backwardValid d ((packSector (s+1) (attachParticle d x i w n)).2,u) [] := by
  obtain ⟨a,ha,hclear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hn.outgoing hd hx hc).clear
  refine ⟨a,ha,fun u hu => ?_⟩
  rw [backwardValid,ValidCode]
  exact ⟨hu.1,fun b hb => hclear ⟨hb.1,by linarith [hb.2,hu.2]⟩⟩

theorem cleanNormal.valid (hn : cleanNormal d x i w n) (hd : 0 < d)
    (hx : x ∈ permitted d s) (ht : 0 < t)
    (hr : let z := packSector (s+1) (attachParticle d x i w n)
          RegularRay d (intercept 0 z.2.1 (-z.2.2))) :
    attachParticle d x i w n ∈ fluxDomain d (s+1) t := by
  by_cases hc : attachParticle d x i w n ∈ closedTuple d (s+1)
  · let z := packSector (s+1) (attachParticle d x i w n)
    exact Or.inl (Or.inr (codeExists (a := ⟨0,z.2.1,-z.2.2⟩) hd ht (hn.outgoing hd hx hc) hr))
  exact Or.inr hc

theorem lonePermitted (d : ℝ) (x : GasTuple 1) : x ∈ permitted d 1 :=
  fun i j hij => False.elim (hij (Subsingleton.elim i j))

theorem pairClear {x v : Fin 2 → R3} (ho : Outgoing d x v)
    (he : ‖x 1-x 0‖ = d) (ht : 0 < t) : drift x v t ∈ allowed d 2 := by
  intro i j hij
  have hh : ‖x i-x j‖ = d := by
    fin_cases i <;> fin_cases j <;> simp_all [norm_sub_rev (x 0) (x 1)]
  rcases ho i j hij with hs|⟨ha,hb⟩
  · exact (hs.ne hh.symm).elim
  exact ha.trans_lt (pairExit x v i j hb ht)

theorem loneAttach {x : GasTuple 1} {i : Fin 1} (hd : 0 < d) (ht : 0 < t)
    (hn : cleanNormal d x i w n) :
    backwardValid d ((packSector 2 (attachParticle d x i w n)).2,t) [] := by
  let z := attachParticle d x i w n
  have he : ‖(z 1).1-(z 0).1‖ = d := by
    have hi : i.succ = (1 : Fin 2) := by fin_cases i; rfl
    rw [← hi,(attachIncoming d x i w n hn).1,norm_smul,hn.1,mul_one,Real.norm_of_nonneg hd.le]
  have hc : z ∈ closedTuple d 2 := by
    change ∀ a b : Fin 2, a ≠ b → d ≤ ‖(z a).1-(z b).1‖
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [norm_sub_rev (z 0).1 (z 1).1]
  rw [backwardValid,ValidCode]
  exact ⟨ht,fun u hu => pairClear (hn.outgoing hd (lonePermitted d x) hc) he hu.1⟩
end P23081
