import RoutePermutation
open MeasureTheory Set Filter
namespace P23081
variable {N : ℕ} {d : ℝ}

theorem forgetPermute (p : Equiv.Perm (Fin N)) (z : Sector N) :
    forgetLabels ⟨N,permuteSector p z⟩ = forgetLabels ⟨N,z⟩ := by
  have he := congrArg Finset.val (Finset.map_univ_equiv p)
  rw [Finset.map_val] at he
  have hh := congrArg (Multiset.map (zipPhase N z)) he
  rw [Multiset.map_map] at hh
  exact congrArg Snapshot.mk hh

theorem forgetSize (z : Cloud) : (forgetLabels z).particles.card = z.1 := by
  simp [forgetLabels]

theorem matchSnapshot (hd : 0 < d) {x y : Sector N} (hx : x.1 ∈ allowed d N)
    (he : forgetLabels ⟨N,x⟩ = forgetLabels ⟨N,y⟩) :
    ∃ p : Equiv.Perm (Fin N), y = permuteSector p x := by
  have hh : (Finset.univ : Finset (Fin N)).val.map (zipPhase N x) =
      (Finset.univ : Finset (Fin N)).val.map (zipPhase N y) := congrArg Snapshot.particles he
  have hu (i : Fin N) : ∃ j, zipPhase N y j = zipPhase N x i := by
    have hi : zipPhase N x i ∈ (Finset.univ : Finset (Fin N)).val.map (zipPhase N y) := by
      rw [← hh]; exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hi
    exact ⟨j,hj⟩
  choose f hf using hu
  have hfi : Function.Injective f := by
    intro i j hij
    by_contra hn
    have hxy : x.1 i = x.1 j :=
      congrArg Prod.fst ((hf i).symm.trans ((congrArg (zipPhase N y) hij).trans (hf j)))
    have hl := hx i j hn
    rw [hxy,sub_self,norm_zero] at hl
    exact hd.not_ge hl.le
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  have heq (j : Fin N) : zipPhase N y j = zipPhase N x (e.symm j) := by
    have h : zipPhase N y (e (e.symm j)) = _ := hf (e.symm j)
    rwa [e.apply_symm_apply] at h
  exact ⟨e.symm,Prod.ext (funext fun j => congrArg Prod.fst (heq j))
    (funext fun j => congrArg Prod.snd (heq j))⟩

theorem evolveSnapshotEq (hd : 0 < d) (t : ℝ) {z u : Cloud}
    (he : forgetLabels z = forgetLabels u) :
    forgetLabels (evolve d z t) = forgetLabels (evolve d u t) := by
  have hn : z.1 = u.1 := by rw [← forgetSize z,← forgetSize u,he]
  rcases z with ⟨N,x⟩
  rcases u with ⟨M,y⟩
  change N = M at hn
  subst M
  by_cases hx : x.1 ∈ allowed d N
  · obtain ⟨p,rfl⟩ := matchSnapshot hd hx he
    exact (congrArg (fun r => forgetLabels ⟨N,r⟩) (permuteEvolve (v := x.2) (t := t) hd hx p) |>.trans
      (forgetPermute p _)).symm
  have hy : y.1 ∉ allowed d N := by
    intro h
    obtain ⟨p,hp⟩ := matchSnapshot hd h he.symm
    apply hx
    rw [hp]; exact permuteAllowed h p
  rw [evolveOutside (show (⟨N,x⟩ : Cloud) ∉ noOverlap d from hx),
      evolveOutside (show (⟨N,y⟩ : Cloud) ∉ noOverlap d from hy),he]
end P23081
