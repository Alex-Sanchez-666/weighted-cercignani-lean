import AngularGap
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

abbrev Phase (d : ℕ) := Vel d × Vel d

def cm (p : Phase d) : Phase d := ((2:ℝ)⁻¹ • (p.1+p.2),p.1-p.2)
def assemble (q : Phase d) : Phase d :=
  (q.1 + (2:ℝ)⁻¹ • q.2, q.1 - (2:ℝ)⁻¹ • q.2)

@[fun_prop] theorem cm_cont : Continuous (cm (d:=d)) := by unfold cm; fun_prop
@[fun_prop] theorem assemble_cont : Continuous (assemble (d:=d)) := by unfold assemble; fun_prop

@[simp] theorem cm_assemble (q : Phase d) : cm (assemble q) = q := by
  apply Prod.ext <;> dsimp [cm,assemble] <;> module
@[simp] theorem assemble_cm (p : Phase d) : assemble (cm p) = p := by
  apply Prod.ext <;> dsimp [cm,assemble] <;> module

def cmEquiv (d : ℕ) : Phase d ≃ᵐ Phase d :=
  { toFun := cm
    invFun := assemble
    left_inv := assemble_cm
    right_inv := cm_assemble
    measurable_toFun := cm_cont.measurable
    measurable_invFun := assemble_cont.measurable }

theorem cm_preserves : MeasurePreserving (cm (d:=d)) := by
  have h := (MeasurePreserving.id (volume : Measure (Vel d))).skew_product
    (μc:=volume) (μd:=volume) (g:=fun u w => (2:ℝ)⁻¹ • u + w)
    (by unfold uncurry; fun_prop)
    (Eventually.of_forall (fun u => (measurePreserving_add_left volume ((2:ℝ)⁻¹ • u)).map_eq))
  have h' := Measure.measurePreserving_swap.comp (h.comp (measurePreserving_sub_prod volume volume))
  convert h' using 1
  funext p
  apply Prod.ext
  · dsimp [cm]; module
  · rfl

theorem assemble_preserves : MeasurePreserving (assemble (d:=d)) :=
  cm_preserves.symm (cmEquiv d)

def collide (Q : Iso d) (p : Phase d) := assemble ((cm p).1, Q (cm p).2)

theorem collide_preserves (Q : Iso d) : MeasurePreserving (collide Q) :=
  assemble_preserves.comp (((MeasurePreserving.id volume).prod Q.measurePreserving).comp cm_preserves)

@[fun_prop] theorem collide_cont (Q : Iso d) : Continuous (collide Q) := by
  unfold collide; fun_prop

theorem collide_add (Q : Iso d) (p q : Phase d) :
    collide Q (p+q) = collide Q p + collide Q q := by
  have he : (p.1+q.1) - (p.2+q.2) = p.1-p.2 + (q.1-q.2) := by abel
  apply Prod.ext <;> dsimp [collide,cm,assemble] <;> rw [he,map_add] <;> module

def state (v : Vel d) (r : ℝ) (k : Dir d) : Phase d := assemble (v,r • k.val)
@[simp] theorem cm_state (v : Vel d) (r : ℝ) (k : Dir d) : cm (state v r k) = (v,r • k.val) :=
  cm_assemble _

@[simp] theorem collide_state (Q : Iso d) (v : Vel d) (r : ℝ) (k : Dir d) :
    collide Q (state v r k) = state v r (turn Q k) := by
  simp [collide,cm_state,map_smul]; rfl

theorem phase_lintegral [NeZero d] {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p) = ∫⁻ v, ∫⁻ r, ∫⁻ k, F (state v r.val k) ∂surf d ∂rays d := by
  rw [← assemble_preserves.lintegral_comp hF,show (volume : Measure (Phase d)) = volume.prod volume from rfl,
      lintegral_prod _ (by apply Measurable.aemeasurable; fun_prop)]
  exact lintegral_congr fun v => radial_split (f:=fun u => F (assemble (v,u))) (by fun_prop)

end P23081.V3

