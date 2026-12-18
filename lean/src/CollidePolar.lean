import CenterChange
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def radius (p : Phase d) := ‖p.1 - p.2‖
def after (p : Phase d) (σ : Dir d) : Phase d :=
  (out p.1 p.2 σ.val,out p.1 p.2 (-σ.val))

@[fun_prop] theorem radius_cont : Continuous (radius (d:=d)) := by unfold radius; fun_prop

@[fun_prop] theorem state_cont :
    Continuous (fun z : Vel d × ℝ × Dir d => state z.1 z.2.1 z.2.2) := by unfold state; fun_prop
@[fun_prop] lemma state_cont_right (v : Vel d) (r : ℝ) :
    Continuous (state v r) := by unfold state; fun_prop

theorem rel_state (v : Vel d) (r : ℝ) (k : Dir d) :
    (state v r k).1 - (state v r k).2 = r • k.val :=
  congrArg Prod.snd (cm_state v r k)

@[simp] theorem radius_state (v : Vel d) (r : Radius) (k : Dir d) :
    radius (state v r.val k) = r.val := by
  rw [radius,rel_state,norm_smul,unit_dir,mul_one,Real.norm_eq_abs,abs_of_pos r.property]

@[simp] theorem after_state (v : Vel d) (r : Radius) (k σ : Dir d) :
    after (state v r.val k) σ = state v r.val σ := by
  have h := congrArg Prod.fst (cm_state v r.val k)
  dsimp only [cm] at h
  have hn := radius_state v r k
  unfold radius at hn
  simp only [after,out,hn,h]
  simp only [state,assemble,smul_smul,smul_neg,sub_eq_add_neg,div_eq_inv_mul]

@[simp] theorem angle_state (v : Vel d) (r : Radius) (k σ : Dir d) :
    angle ((state v r.val k).1 - (state v r.val k).2) σ.val = arc (k,σ) := by
  have hn := radius_state v r k
  unfold radius at hn
  rw [angle,hn,rel_state,real_inner_smul_left,mul_div_cancel_left₀ _ (ne_of_gt r.property)]
  rfl

def angleAt (p : Phase d) (σ : Dir d) := angle (p.1 - p.2) σ.val
def collisions (B : Kernel) (F : Phase d × Phase d → ℝ≥0∞) :=
  ∫⁻ v, ∫⁻ w, ∫⁻ σ, ENNReal.ofReal (B (radius (v,w)) (angleAt (v,w) σ)) *
    F ((v,w),after (v,w) σ) ∂surf d

@[fun_prop] theorem after_cont : Continuous (uncurry (after (d:=d))) := by
  unfold uncurry after out; fun_prop

@[fun_prop] theorem angleAt_meas : Measurable (uncurry (angleAt (d:=d))) := by
  unfold uncurry angleAt angle; fun_prop

variable {B : Kernel} {F : Phase d × Phase d → ℝ≥0∞}

theorem collisions_polar [NeZero d] (hB : Measurable (uncurry B)) (hF : Measurable F) :
    collisions B F =
      ∫⁻ v, ∫⁻ r, ∫⁻ p, ENNReal.ofReal (B r.val (arc p)) *
        F (state v r.val p.1,state v r.val p.2) ∂surfPair d ∂rays d := by
  let G := fun z : Phase d × Dir d =>
    ENNReal.ofReal (B (radius z.1) (angleAt z.1 z.2)) * F (z.1,after z.1 z.2)
  have hm : Measurable G :=
    ((hB.comp ((radius_cont.measurable.comp measurable_fst).prodMk angleAt_meas)).ennreal_ofReal).mul
      (hF.comp (measurable_fst.prodMk after_cont.measurable))
  have hl := hm.lintegral_prod_right' (ν:=surf d)
  refine Eq.trans (lintegral_prod _ hl.aemeasurable).symm ?_
  refine (phase_lintegral hl).trans ?_
  refine lintegral_congr fun v => lintegral_congr fun r => ?_
  rw [lintegral_prod _ (by
    apply Measurable.aemeasurable
    exact ((hB.comp (measurable_const.prodMk arc_cont.measurable)).ennreal_ofReal).mul
      (hF.comp (((state_cont_right _ _).measurable.comp measurable_fst).prodMk
        ((state_cont_right _ _).measurable.comp measurable_snd))))]
  simp only [G,radius_state,angleAt,angle_state,after_state]

theorem collision_reversal [NeZero d] (hB : Measurable (uncurry B)) (hF : Measurable F) :
    collisions B (fun z => F z.swap) = collisions B F := by
  rw [collisions_polar hB (F:=fun z => F z.swap) (hF.comp measurable_swap),collisions_polar hB hF]
  refine lintegral_congr fun v => lintegral_congr fun r => ?_
  have hh := (Measure.measurePreserving_swap (μ:=surf d) (ν:=surf d)).lintegral_comp
    (f:=fun p : Pair d => ENNReal.ofReal (B r.val (arc p)) *
      F (state v r.val p.1,state v r.val p.2))
    (((hB.comp (measurable_const.prodMk arc_cont.measurable)).ennreal_ofReal).mul
      (hF.comp (((state_cont_right _ _).measurable.comp measurable_fst).prodMk
        ((state_cont_right _ _).measurable.comp measurable_snd))))
  simpa only [swap_arc,Prod.fst_swap,Prod.snd_swap,Prod.swap_prod_mk] using hh

end P23081.V3

