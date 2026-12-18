import StrongLimit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def Invariant (F : Phase d → ℝ) := ∀ Q : Iso d, F ∘ collide Q =ᵐ[volume] F

variable {U : ℕ → Phase d → ℝ} {F : Phase d → ℝ}

lemma SpinClose.subseq (h : SpinClose U) {φ : ℕ → ℕ} (hφ : StrictMono φ) : SpinClose (U ∘ φ) :=
  fun ε he => hφ.tendsto_atTop.eventually (h ε he)

theorem SpinClose.limit (h : SpinClose U) (hu : ∀ n, SqInt (U n)) (hf : SqInt F)
    (ht : Strong2 U F) : Invariant F := by
  intro Q
  apply (hf.pull (collide_preserves Q)).eq_ae hf
  refine (mass2_nn _).antisymm' (le_of_forall_pos_le_add fun ε he => ?_)
  obtain ⟨n,hn,hh⟩ := ((h (ε/10) (by positivity)).and
    ((show Tendsto _ _ _ from ht).eventually (gt_mem_nhds (by linarith : (0:ℝ)<ε/10)))).exists
  have hi := mass2_triangle (hf.pull (collide_preserves Q)) ((hu n).pull (collide_preserves Q)) hf
  rw [show F ∘ collide Q - U n ∘ collide Q = (F - U n) ∘ collide Q from rfl,
    mass2_collide,mass2_sub hf (hu n),pair2_comm] at hi
  have hj := mass2_triangle ((hu n).pull (collide_preserves Q)) (hu n) hf
  change mass2 (U n - F) < ε / 10 at hh
  rw [mass2_sub (hu n) hf] at hh hj
  linarith [hn Q]

theorem Invariant.squared {v : Vel d → ℝ} (h : Invariant (tensor2 v v)) :
    Invariant (tensor2 (fun x => v x ^ 2) (fun x => v x ^ 2)) := by
  intro Q
  filter_upwards [h Q] with p hp
  simp only [comp_apply,tensor2,← mul_pow]
  exact congrArg (fun a : ℝ => a^2) hp

set_option maxHeartbeats 650000 in
theorem compact_density {H₀ : ℝ} {f : ℕ → Vel d → ℝ} (h : ∀ n, Gas H₀ (f n))
    (hs : SpinClose (fun n => rootPair (f n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Vel d → ℝ, SqInt v ∧
      Strong2 ((fun n => root (f n)) ∘ φ) v ∧ mass2 v = 1 ∧
      Invariant (tensor2 (fun x => v x ^ 2) (fun x => v x ^ 2)) := by
  obtain ⟨φ,hφ,v,hv,ht⟩ := compact_root h hs
  have hu : ∀ n, SqInt (root (f (φ n))) := fun n => (h _).root_sq
  have ht' : Strong2 (fun n => root (f (φ n))) v := ht
  have hc : SpinClose (fun n => tensor2 (root (f (φ n))) (root (f (φ n)))) := hs.subseq hφ
  have hh := hc.limit (fun n => (hu n).tensor (hu n)) (hv.tensor hv) (ht'.tensor ht' hu hu hv hv)
  refine ⟨φ,hφ,v,hv,ht,?_,hh.squared⟩
  apply tendsto_nhds_unique (ht'.mass hu hv)
  simp only [fun n => (h n).root_mass]
  exact tendsto_const_nhds

end P23081.V3

