import SpinSmoothing
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def variation (f g : Vel d → ℝ) := tensor2 f g + tensor2 g f

variable {f g : Vel d → ℝ}

lemma smooth_variation (hf : Integrable f) (hg : Integrable g) (t : ℝ) (p : Phase d) :
    smoothPair t (variation f g) p = variation (smoothG t f) (smoothG t g) p := by
  have hi {u w : Vel d → ℝ} (hu : Integrable u) (hw : Integrable w) :
      Integrable (fun v => tensor2 u w v * tensor2 maxwell maxwell (p-t • v)) := by
    rw [tensor_kernel]
    exact (smoothG_int hu t p.1).mul_prod (smoothG_int hw t p.2)
  unfold variation
  rw [Pi.add_apply,← smooth_tensor,← smooth_tensor]
  simp only [smoothPair,Pi.add_apply,add_mul,integral_add (hi hf hg) (hi hg hf)]

lemma shift_central (c u v : Vel d) (h : ‖u‖ = ‖v‖) :
    ∃ Q : Iso d, collide Q (c+u,c-u) = (c+v,c-v) := by
  apply collide_shift
  · dsimp; abel
  · dsimp
    rw [show c+u-(c-u) = (2:ℝ) • u by module,
        show c+v-(c-v) = (2:ℝ) • v by module,norm_smul,norm_smul,h]

lemma Invariant.log_smooth (h : Invariant (tensor2 f f)) (hf : Integrable f) (hn : 0 ≤ f)
    (ha : ∫ v, f v = 1) (t : ℝ) : PairInvariant (fun x => log (smoothG t f x)) := by
  intro c u v hv
  obtain ⟨Q,hQ⟩ := shift_central c u v hv
  have he := h.smooth t Q (c+u,c-u)
  rw [hQ,smooth_tensor,smooth_tensor] at he
  have hp (x) := (smoothG_pos hf hn ha t x).ne'
  rw [← Real.log_mul (hp _) (hp _),← Real.log_mul (hp _) (hp _)]
  exact congrArg Real.log he.symm

lemma Invariant.ratio_smooth (h : Invariant (variation f g)) (h' : Invariant (tensor2 g g))
    (hf : Integrable f) (hg : Integrable g) (hn : 0 ≤ g) (ha : ∫ v, g v = 1) (t : ℝ) :
    PairInvariant (fun x => smoothG t f x / smoothG t g x) := by
  intro c u v hv
  obtain ⟨Q,hQ⟩ := shift_central c u v hv
  have he := h.smooth t Q (c+u,c-u)
  have he' := h'.smooth t Q (c+u,c-u)
  rw [hQ,smooth_variation hf hg,smooth_variation hf hg] at he
  rw [hQ,smooth_tensor,smooth_tensor] at he'
  have hp (x) := (smoothG_pos hg hn ha t x).ne'
  have aux (a b : Vel d) : smoothG t f a / smoothG t g a + smoothG t f b / smoothG t g b =
      variation (smoothG t f) (smoothG t g) (a,b) / tensor2 (smoothG t g) (smoothG t g) (a,b) := by
    simp only [variation,tensor2,Pi.add_apply]
    rw [div_add_div _ _ (hp a) (hp b)]
  rw [aux,aux,he,he']

end P23081.V3

