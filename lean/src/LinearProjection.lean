import ProjectionThree
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : R3 → ℝ} {a : Coeff}

lemma GaussianL2.residual (h : GaussianL2 g) (a : Coeff) :
    SqInt (gaussLift (g-mode a)) := by
  convert h.lift.sub (gaussian_mode a).lift using 1
  funext x
  simp only [Pi.sub_apply,gaussLift,mul_sub]

lemma transverse_residual (h : Projects g a) : Transverse (gaussLift (g-mode a)) := by
  intro u b c
  rw [← h (u,b,c)]
  apply integral_congr_ae; filter_upwards with x
  rw [perturb,perturb,← mul_assoc,← sq,bell_sq,gaussLift,← mul_assoc,← sq,
    Real.sq_sqrt (maxwell_pos _).le,standard3]
  rfl

def quadDensity (g : Vel d → ℝ) (z : Event d) :=
  ENNReal.ofReal (equil z.1 * (g z.2.1 + g z.2.2 - (g z.1.1 + g z.1.2))^2)

def linearForm (B : Kernel) (g : Vel d → ℝ) : ℝ≥0∞ :=
  (4:ℝ≥0∞)⁻¹ * collisions B (quadDensity g)

lemma lift_identity (g : Vel d → ℝ) (p : Phase d) :
    changePair (gaussLift g) p = √(equil p) * (g p.1+g p.2) := by
  simp only [changePair,gaussLift,variation,root,Pi.add_apply,tensor2,equil,
    Real.sqrt_mul (maxwell_pos _).le]
  ring

lemma mode_elastic (p : Phase 3) (σ : Dir 3) (a : Coeff) :
    mode a (after p σ).1 + mode a (after p σ).2 = mode a p.1 + mode a p.2 := by
  have hs : (after p σ).1 + (after p σ).2 = p.1+p.2 := by
    unfold after out; dsimp; module
  have he : ‖(after p σ).1‖^2+‖(after p σ).2‖^2 = ‖p.1‖^2+‖p.2‖^2 :=
    collision_norm _ _ _ (unit_dir σ)
  have ht := congrArg (fun x => ⟪a.2.1,x⟫) hs
  simp only [inner_add_right] at ht
  unfold mode
  linarith [congrArg (a.2.2 * ·) he]

theorem linear_projected (B : Kernel) (g : R3 → ℝ) (a : Coeff) :
    dirForm B (changePair (gaussLift (g-mode a))) = 4*linearForm B g := by
  rw [linearForm,← mul_assoc,ENNReal.mul_inv_cancel (by norm_num : (4:ℝ≥0∞) ≠ 0)
    (by finiteness),one_mul,dirForm,collisions,collisions]
  apply lintegral_congr; intro x
  apply lintegral_congr; intro y
  apply lintegral_congr; intro σ
  have hm : equil (after (x,y) σ) = equil (x,y) := maxwell_product _ _ _ (unit_dir σ)
  dsimp only [deltaSq,quadDensity]
  rw [lift_identity,lift_identity,hm,← mul_sub,mul_pow,Real.sq_sqrt (equil_pos _).le]
  simp only [Pi.sub_apply]
  have hu := mode_elastic (x,y) σ a
  have he : ∀ p q : Phase 3, mode a q.1 + mode a q.2 = mode a p.1 + mode a p.2 →
      (g q.1-mode a q.1+(g q.2-mode a q.2))-(g p.1-mode a p.1+(g p.2-mode a p.2)) =
      g q.1+g q.2-(g p.1+g p.2) := by intros; linarith
  rw [he _ _ hu]

end P23081.V3

