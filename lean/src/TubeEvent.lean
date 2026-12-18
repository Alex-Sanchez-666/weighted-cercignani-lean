import TubePhase
open MeasureTheory Real Set Filter
namespace P23081

def tubeEvent (a v : R3) (d : ℝ) (D : Set (R3 × ℝ × R3)) (p : GasState) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ n : R3, ‖n‖ = 1 ∧ (p.2,r,n) ∈ D ∧
    p.1 + r • p.2 = a + r • v - d • n

theorem tubeEventSet (a v : R3) (d : ℝ) (D : Set (R3 × ℝ × R3)) :
    {p | tubeEvent a v d D p} = tubeState a v d '' stateCut D := by
  ext p
  constructor
  · rintro ⟨r,hr,n,hn,hh,he⟩
    obtain ⟨he',hu⟩ := tubePolar hr hn
    refine ⟨(r • n,p.2),?_,Prod.ext ?_ rfl⟩
    · change r • n ≠ 0 ∧ (p.2,‖r • n‖,tubeNormal (r • n)) ∈ D
      rw [he',hu]
      exact ⟨norm_pos_iff.mp (he'.symm ▸ hr : 0 < ‖r • n‖),hh⟩
    change a + ‖r • n‖ • (v-p.2) - d • tubeNormal (r • n) = p.1
    rw [he',hu,smul_sub,eq_sub_iff_add_eq.mpr he]
    abel
  rintro ⟨⟨z,w⟩,⟨hz,hh⟩,rfl⟩
  refine ⟨‖z‖,norm_pos_iff.mpr hz,tubeNormal z,tubeUnit hz,hh,?_⟩
  change a + ‖z‖ • (v-w) - d • tubeNormal z + ‖z‖ • w = _
  rw [smul_sub]
  abel

theorem tubeEventUnique (a v : R3) {d : ℝ} (hd : 0 < d) {b : Bool}
    {D : Set (R3 × ℝ × R3)} (hs : tubeOneSide D v b)
    {w n m : R3} {r s : ℝ} (hr : 0 < r) (hs' : 0 < s) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hx : (w,r,n) ∈ D) (hy : (w,s,m) ∈ D)
    (he : a + r • (v-w) - d • n = a + s • (v-w) - d • m) : r = s ∧ n = m := by
  obtain ⟨h1,h2⟩ := tubePolar hr hn
  obtain ⟨h3,h4⟩ := tubePolar hs' hm
  have hi := (tubeInjective a (v-w) hd b).mono
    (tubeCutSide (D := {p | (w,p) ∈ D}) (hs w))
  have heq : r • n = s • m := by
    apply hi
    · exact ⟨norm_pos_iff.mp (h1.symm ▸ hr : 0 < ‖r • n‖),by simpa only [h1,h2,mem_setOf_eq] using hx⟩
    · exact ⟨norm_pos_iff.mp (h3.symm ▸ hs' : 0 < ‖s • m‖),by simpa only [h3,h4,mem_setOf_eq] using hy⟩
    simpa only [tubePoint,h1,h2,h3,h4] using he
  exact ⟨h1.symm.trans ((congrArg norm heq).trans h3),
    h2.symm.trans ((congrArg tubeNormal heq).trans h4)⟩
end P23081
