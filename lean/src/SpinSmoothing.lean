import SmoothedDensity
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

lemma collide_affine (Q : Iso d) (x v : Phase d) (t : ℝ) :
    collide Q (x-t • v) = collide Q x - t • collide Q v := by
  have he : (x-t • v).1 - (x-t • v).2 = (x.1-x.2) - t • (v.1-v.2) := by
    dsimp; module
  dsimp at he
  apply Prod.ext <;> dsimp [collide,assemble,cm] <;> rw [he,map_sub,map_smul] <;> module

lemma M_collide (Q : Iso d) (p : Phase d) :
    tensor2 maxwell maxwell (collide Q p) = tensor2 maxwell maxwell p := by
  have he (q : Phase d) : ‖(assemble q).1‖^2 + ‖(assemble q).2‖^2 =
      2*‖q.1‖^2 + (1/2)*‖q.2‖^2 := by
    simp only [assemble,norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)]
    ring
  have h : ‖(collide Q p).1‖^2 + ‖(collide Q p).2‖^2 = ‖p.1‖^2 + ‖p.2‖^2 := by
    rw [collide,he,Q.norm_map,← he (cm p),assemble_cm]
  simp only [tensor2,maxwell,mul_mul_mul_comm _ (exp _) _ (exp _),← Real.exp_add]
  congr 2
  linarith

def smoothPair (t : ℝ) (F : Phase d → ℝ) (p : Phase d) :=
  ∫ v, F v * tensor2 maxwell maxwell (p-t • v)

lemma Invariant.smooth {F : Phase d → ℝ} (h : Invariant F) (t : ℝ) (Q : Iso d) (p : Phase d) :
    smoothPair t F (collide Q p) = smoothPair t F p := by
  unfold smoothPair
  rw [← MeasurePreserving.integral_comp' (f:=turnBoth Q) (collide_preserves Q)
    (fun v => F v * tensor2 maxwell maxwell (collide Q p-t • v))]
  apply integral_congr_ae
  filter_upwards [h Q] with v hv
  change F (collide Q v) = F v at hv
  change F (collide Q v) * tensor2 maxwell maxwell (collide Q p - t • collide Q v) = _
  rw [hv,← collide_affine,M_collide]

lemma tensor_kernel (f g : Vel d → ℝ) (t : ℝ) (p : Phase d) :
    (fun v => tensor2 f g v * tensor2 maxwell maxwell (p-t • v)) =
    tensor2 (fun x => f x * maxwell (p.1-t • x)) (fun x => g x * maxwell (p.2-t • x)) := by
  ext v; exact mul_mul_mul_comm _ _ _ _

lemma smooth_tensor (f g : Vel d → ℝ) (t : ℝ) (p : Phase d) :
    smoothPair t (tensor2 f g) p = tensor2 (smoothG t f) (smoothG t g) p := by
  rw [smoothPair,tensor_kernel]
  exact integral_prod_mul (fun x => f x * maxwell (p.1-t • x)) (fun x => g x * maxwell (p.2-t • x))

end P23081.V3

