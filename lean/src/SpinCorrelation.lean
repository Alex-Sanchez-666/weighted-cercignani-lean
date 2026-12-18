import ShiftCorrelation
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def turnBoth (Q : Iso d) : Phase d ≃ᵐ Phase d where
  toFun := collide Q
  invFun := collide Q.symm
  left_inv := fun p => by simp [collide]
  right_inv := fun p => by simp [collide]
  measurable_toFun := (collide_cont _).measurable
  measurable_invFun := (collide_cont _).measurable

lemma mass2_collide (Q : Iso d) (F : Phase d → ℝ) :
    mass2 (F ∘ collide Q) = mass2 F :=
  MeasurePreserving.integral_comp' (f:=turnBoth Q) (collide_preserves Q) (fun x => (F x)^2)

theorem corr_collide (Q : Iso d) (F : Phase d → ℝ) (p : Phase d) :
    corr (F ∘ collide Q) p = corr F (collide Q p) := by
  change (∫ x : Phase d, F (collide Q (x+p))* F (collide Q x)) = _
  simp_rw [collide_add]
  exact MeasurePreserving.integral_comp' (f:=turnBoth Q) (collide_preserves Q)
    (fun x => F (x+collide Q p)* F x)

instance phaseRight (d : ℕ) : Measure.IsAddRightInvariant (volume : Measure (Phase d)) where
  map_add_right_eq_self p :=
    ((measurePreserving_add_right volume p.1).prod (measurePreserving_add_right volume p.2)).map_eq

variable {F : Phase d → ℝ}

theorem corr_spin (h : SqInt F) (Q : Iso d) (p : Phase d) :
    |corr F (collide Q p) - corr F p| ≤
      2 * √(mass2 F) * √(mass2 (F ∘ collide Q - F)) := by
  let T := F ∘ collide Q
  have ht := h.pull (collide_preserves Q)
  have he : slide p T - slide p F = slide p (T-F) := rfl
  have hi := ((ht.slide p).sub (h.slide p)).cauchy ht
  have hj := (ht.sub h).cauchy (h.slide p)
  change |pair2 (slide p T - slide p F) T| ≤
    √(mass2 (slide p T - slide p F)) * √(mass2 T) at hi
  rw [pair2_sub (ht.slide p) (h.slide p) ht,he,mass2_slide,
    show mass2 T = mass2 F from mass2_collide _ _] at hi
  rw [pair2_sub ht h (h.slide p),mass2_slide,pair2_comm _ (slide p F),
    pair2_comm F (slide p F)] at hj
  rw [← corr_collide]
  unfold corr
  exact (abs_sub_le _ (pair2 (slide p F) T) _).trans ((add_le_add hi hj).trans_eq (by dsimp [T]; ring))

theorem collide_shift {p q : Phase d}
    (hs : p.1+p.2 = q.1+q.2) (hr : ‖p.1-p.2‖ = ‖q.1-q.2‖) :
    ∃ Q : Iso d, collide Q p = q := by
  let Q := (Submodule.span ℝ {p.1-p.2 - (q.1-q.2)})ᗮ.reflection
  have h : Q (p.1-p.2) = q.1-q.2 := Submodule.reflection_sub hr
  refine ⟨Q,?_⟩
  rw [collide,show ((cm p).1,Q (cm p).2) = cm q by simp [cm,hs,h],assemble_cm]

lemma split_collision {u v : Vel d} (h : ⟪u,v⟫ = 0) :
    ∃ Q : Iso d, collide Q (u,v) = (u+v,0) := by
  apply collide_shift
  · simp
  · simp only [sub_zero]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real,norm_add_sq_real,h]
    ring

lemma radial_collision {u v : Vel d} (h : ‖u‖ = ‖v‖) :
    ∃ Q : Iso d, collide Q (u,-u) = (v,-v) := by
  apply collide_shift
  · simp
  · simp only [sub_neg_eq_add,← two_smul ℝ,norm_smul,h]

end P23081.V3

