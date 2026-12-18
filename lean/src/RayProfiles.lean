import WpIntegralLimits
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def RayLe (P Q : ℝ → ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ x, 1 ≤ x → P x ≤ C * Q x
def RayCmp (P Q : ℝ → ℝ) := RayLe P Q ∧ RayLe Q P

variable {P Q T : ℝ → ℝ} {q : ℝ}

lemma RayLe.below (h : RayLe P Q) : Below P Q := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,(eventually_ge_atTop (1:ℝ)).mono h⟩

lemma RayCmp.cmp (h : RayCmp P Q) : Comparable P Q := ⟨h.1.below,h.2.below⟩

lemma RayLe.trans (h : RayLe P Q) (h' : RayLe Q T) : RayLe P T := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := h'
  exact ⟨C*D,mul_pos hc hd,fun x hx => (h x hx).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (k x hx) hc.le)⟩

lemma RayCmp.chain (h : RayCmp P Q) (k : RayCmp Q T) : RayCmp P T :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

lemma RayCmp.same (h : ∀ x : ℝ, 1 ≤ x → P x = Q x) : RayCmp P Q := by
  constructor <;> exact ⟨1,zero_lt_one,fun x hx => by simp [h x hx]⟩

lemma RayLe.ramp (h : RayLe P Q) (q : ℝ) : RayLe (V3.ramp q P) (V3.ramp q Q) := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,?_⟩
  intro x hx
  rw [V3.ramp,V3.ramp,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h x hx) (Real.rpow_nonneg (zero_le_one.trans hx) _)

lemma RayCmp.ramp (h : RayCmp P Q) (q : ℝ) : RayCmp (V3.ramp q P) (V3.ramp q Q) :=
  ⟨h.1.ramp q,h.2.ramp q⟩

lemma RayCmp.profile (h : RayCmp P Q) (hq : Profile Q) (hm : Measurable P) :
    Profile P := by
  obtain ⟨⟨C,hc,hc'⟩,D,hd,hd'⟩ := h
  obtain ⟨E,he,he'⟩ := hq.comp
  have hp : ∀ x, 1 ≤ x → 0 < P x := fun x hx =>
    pos_of_mul_pos_right ((hq.pos _ hx).trans_le (hd' _ hx)) hd.le
  refine ⟨hm,hp,1+C*(E*D),le_add_of_nonneg_right (by positivity),?_⟩
  intro x y hx hy h₁ h₂
  apply (hc' _ hx).trans
  apply le_trans (mul_le_mul_of_nonneg_left (he' _ _ hx hy h₁ h₂) hc.le)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hd' _ hy) (zero_le_one.trans he)) hc.le)
  rw [add_mul,one_mul,mul_assoc C,mul_assoc E]
  exact le_add_of_nonneg_left (hp y hy).le

end P23081.V3

