import TreeInitial
open MeasureTheory Real Set Filter
namespace P23081
variable {s : ℕ} {d : ℝ}

noncomputable def signedBranch (d : ℝ) (p : GasTuple (s+1) → ℝ)
    (x : GasTuple s) (i : Fin s) :=
  ∫ w : R3, ∫ n, inner ℝ ((x i).2-w) n * p (attachParticle d x i w n) ∂surface

def FluxIntegrable (d : ℝ) (p : GasTuple (s+1) → ℝ) (x : GasTuple s) : Prop :=
  ∀ i, Integrable (fun w : R3 =>
    ∫ n, |inner ℝ ((x i).2-w) n| * |p (attachParticle d x i w n)| ∂surface)

theorem signedBound {p : GasTuple (s+1) → ℝ} {x : GasTuple s} (hi : FluxIntegrable d p x) :
    |∑ i, signedBranch d p x i| ≤ ∑ i, branchIntegral d p x i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  unfold signedBranch branchIntegral
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (hi i) ?_)
  filter_upwards with w
  exact abs_integral_le_integral_abs.trans_eq (integral_congr_ae
    (Eventually.of_forall fun n => abs_mul _ _))

def ContactExpansion (D : TreeDomain) (p : TreeField) (d U : ℝ) : Prop :=
  ∀ s t, t ∈ Icc 0 U → ∀ x ∈ D s t, ∃ y : ℝ → GasTuple s,
    (∀ r ∈ Icc 0 t, ParticlePath d r (packSector s (y r)) t (packSector s x)) ∧
    (∀ᵐ r ∂volume.restrict (Ioc 0 t), FluxIntegrable d (p (s+1) r) (y r) ∧
      ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ n ∂surface, attachParticle d (y r) i w n ∈ D (s+1) r) ∧
    IntegrableOn (fun r => ∑ i : Fin s, branchIntegral d (p (s+1) r) (y r) i) (Ioc 0 t) ∧
    p s t x = p s 0 (y 0) +
      ∫ r in Ioc 0 t, ∑ i : Fin s, signedBranch d (p (s+1) r) (y r) i

theorem CloudWindow.fluxTree {h : R3 → ℝ} {T e A B U : ℝ} {f : GasField} {D : TreeDomain}
    (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (he : ContactExpansion D (contactSeries f d) d U) :
    TreeExpansion D (contactSeries f d) d treeRadius treeSlope U := by
  intro s t ht x hx
  obtain ⟨y,hy,ha,hi,hh⟩ := he s t ht x hx
  have hE (r) (hr : r ∈ Icc 0 t) : treeEnergy (y r) = treeEnergy x := (hy r hr).kinetic.symm
  refine ⟨y,?_,?_⟩
  · filter_upwards [ha,ae_restrict_mem measurableSet_Ioc] with r hr hu
    exact ⟨hE r ⟨hu.1.le,hu.2⟩,hr.2⟩
  rw [hh]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← hE 0 (left_mem_Icc.mpr ht.1)]
    exact hw.startTreeCap hp d (y 0)
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hi (ha.mono fun _ hr => signedBound hr.1))
end P23081
