import ImpactFold
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def kick (v w ω : R3) := inner ℝ (v-w) ω • ω
noncomputable def postProduct (g : R3 → ℝ) (v w y : R3) :=
  g (v+(1/2:ℝ) • (y-(v-w))) * g (w-(1/2:ℝ) • (y-(v-w)))

theorem postEven (g : R3 → ℝ) (v w y : R3) : postProduct g v w (-y) = postProduct g v w y := by
  have h₁ : v+(1/2:ℝ) • (-y-(v-w)) = w-(1/2:ℝ) • (y-(v-w)) := by module
  have h₂ : w-(1/2:ℝ) • (-y-(v-w)) = v+(1/2:ℝ) • (y-(v-w)) := by module
  rw [postProduct,h₁,h₂,mul_comm]; rfl

theorem postImpact (g : R3 → ℝ) (v w ω : R3) :
    postProduct g v w (impactOut (v-w) ω) = g (v-kick v w ω)*g (w+kick v w ω) := by
  have hh : (1/2:ℝ) • (impactOut (v-w) ω-(v-w)) = -kick v w ω := by
    unfold impactOut kick
    module
  rw [postProduct,hh,← sub_eq_add_neg,sub_neg_eq_add]

noncomputable def impactTerm (g : R3 → ℝ) (v w ω : R3) :=
  max (inner ℝ (v-w) ω) 0 * (g (v-kick v w ω)*g (w+kick v w ω)-g v*g w)
noncomputable def impactQ (g : R3 → ℝ) (v : R3) := ∫ w, ∫ ω, impactTerm g v w ω ∂surface

theorem postMeas {g : R3 → ℝ} (hg : Measurable g) (v w : R3) : Measurable (postProduct g v w) := by
  unfold postProduct; fun_prop

theorem impactTermEq {g : R3 → ℝ} (hg : Measurable g) (v w : R3) :
    (Integrable (impactTerm g v w) surface ↔ Integrable (gasTerm g g v w) angles) ∧
    (∫ ω, impactTerm g v w ω ∂surface) = ∫ a, gasTerm g g v w a ∂angles := by
  let f := fun y => postProduct g v w y - g v*g w
  have hm : Measurable f := (postMeas hg v w).sub measurable_const
  have he (y) : f (-y) = f y := by unfold f; rw [postEven]
  have hh : impactTerm g v w = impactTest (v-w) f := by
    funext ω
    unfold impactTerm impactTest f
    rw [postImpact]
  rw [hh]
  exact ⟨impactIntegrable (v-w) hm he,impactIntegral (v-w) hm he⟩

theorem impactQEq {g : R3 → ℝ} (hg : Measurable g) : impactQ g = gasQ g g := by
  funext v
  unfold impactQ gasQ
  simp_rw [(impactTermEq hg v _).2]

theorem GasMild.impactLaw {h : R3 → ℝ} {T e t : ℝ} {f : GasField} (hf : GasMild h e T f)
    (ht : t ∈ Icc 0 T) (x v : R3) :
    f t x v = initialCloud h e (back t 0 x v) v +
      ∫ s in Ioc 0 t, impactQ (f s (back t s x v)) v := by
  have hm (s) : Measurable (f s (back t s x v)) :=
    (hf.sectionMeas s).comp (f := fun y => (back t s x v,y)) (measurable_const.prodMk measurable_id)
  simp_rw [impactQEq (hm _)]
  exact hf.law t ht x v
end P23081
