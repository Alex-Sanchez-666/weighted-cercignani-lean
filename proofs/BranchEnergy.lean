import PhysicalOptimizer
import SurfaceInvariance
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ}

noncomputable def treeEnergy (x : GasTuple s) := ∑ i, (1 + ‖(x i).2‖^2)
noncomputable def backwardKick (v w n : R3) :=
  if 0 < inner ℝ (v-w) n then kick v w n else 0

noncomputable def attachParticle (d : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3) :
    GasTuple (s+1) :=
  let a := backwardKick (x i).2 w n
  Fin.cons ((x i).1 - d • n,w+a)
    (fun j => ((x j).1,(x j).2 - if j = i then a else 0))

theorem treeEnergyNonneg (x : GasTuple s) : 0 ≤ treeEnergy x :=
  Finset.sum_nonneg fun i _ => by positivity

theorem branchEnergy (d : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3) (hn : ‖n‖ = 1) :
    treeEnergy (attachParticle d x i w n) = treeEnergy x + (1+‖w‖^2) := by
  let a := backwardKick (x i).2 w n
  have he : ‖(x i).2-a‖^2 + ‖w+a‖^2 = ‖(x i).2‖^2 + ‖w‖^2 := by
    unfold a backwardKick
    split
    · exact virialEnergy _ _ _ hn
    simp
  have hh (j : Fin s) :
      1 + ‖(x j).2 - (if j = i then a else 0)‖^2 =
      (1 + ‖(x j).2‖^2) + (if j = i then ‖w‖^2 - ‖w+a‖^2 else 0) := by
    by_cases hj : j = i
    · subst j; simp only [if_true]; linarith
    simp [hj]
  rw [treeEnergy,Fin.sum_univ_succ]
  simp only [attachParticle,Fin.cons_zero,Fin.cons_succ]
  change 1+‖w+a‖^2 + (∑ j, (1 + ‖(x j).2 - (if j = i then a else 0)‖^2)) = _
  simp_rw [hh,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  unfold treeEnergy
  rw [Finset.sum_add_distrib]
  ring

theorem ParticlePath.kinetic {d r t : ℝ} {X Y : Cloud} (h : ParticlePath d r X t Y) :
    particleSum (fun z => 1+‖z.2‖^2) Y = particleSum (fun z => 1+‖z.2‖^2) X := by
  induction h with
  | flight => rfl
  | @hit N t ht x v w i j hij n hn hx hi ha hb hc =>
    have he : 1+‖w i‖^2+(1+‖w j‖^2) = 1+‖v i‖^2+(1+‖v j‖^2) := by
      rw [ha,hb,kick]
      have h := virialEnergy (v i) (v j) n hn
      dsimp only at h
      linarith
    exact le_antisymm
      (twoChanges (fun k => 1+‖v k‖^2) (fun k => 1+‖w k‖^2) i j hij
        (fun k hk hl => by simp only [hc k hk hl]) he.le)
      (twoChanges (fun k => 1+‖w k‖^2) (fun k => 1+‖v k‖^2) i j hij
        (fun k hk hl => by simp only [hc k hk hl]) he.ge)
  | trans _ _ h₁ h₂ => exact h₂.trans h₁
end P23081
