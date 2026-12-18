import WholeTrajectory
open MeasureTheory Real Set Filter
namespace P23081
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem involutiveAbsDet (A : E →ₗ[ℝ] E) (h : ∀ u, A (A u) = u) :
    |LinearMap.det A| = 1 := by
  have he : A.comp A = LinearMap.id := LinearMap.ext h
  have hh := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at hh
  nlinarith [sq_abs (LinearMap.det A),abs_nonneg (LinearMap.det A)]

theorem shearDet (P A : E →ₗ[ℝ] E) (hp : ∀ u, P (P u) = P u)
    (ha : ∀ u, P (A u) = P u) (hb : ∀ u, P u = 0 → A u = u) :
    |LinearMap.det A| = 1 := by
  let J := LinearMap.id - (2:ℝ) • P
  have hj (u) : J u = u - (2:ℝ) • P u := rfl
  have hJ := involutiveAbsDet J (by
    intro u; simp only [hj,map_sub,map_smul,hp]; module)
  have h₁ (u) : A (A u) = A u + (A u-u) := by
    have hh := hb (A u-u) (by rw [map_sub,ha,sub_self])
    rw [map_sub] at hh
    exact sub_eq_iff_eq_add'.mp hh
  have h₂ (u) : A (P u) = A u - (u-P u) := by
    have hh := hb (u-P u) (by rw [map_sub,hp,sub_self])
    rw [map_sub] at hh
    rw [← hh]; abel
  have he := involutiveAbsDet (J.comp A) (by
    intro u; simp only [LinearMap.comp_apply,hj,ha,map_add,map_sub,map_smul,hp,h₁,h₂]; module)
  rwa [LinearMap.det_comp,abs_mul,hJ,one_mul] at he

variable {N : ℕ}
noncomputable def atTime (t : ℝ) (u : GasTuple N) (k : Fin N) :=
  (u k).1 + t • (u k).2

noncomputable def posProj (t : ℝ) : GasTuple N →ₗ[ℝ] GasTuple N where
  toFun u k := (atTime t u k,0)
  map_add' u v := by
    funext k; apply Prod.ext <;> simp [atTime]; module
  map_smul' c u := by
    funext k; apply Prod.ext <;> simp [atTime]; module

theorem squareShear (t : ℝ) (D : GasTuple N →L[ℝ] GasTuple N)
    (ha : ∀ u, atTime t (D (D u)) = atTime t u)
    (hb : ∀ u, atTime t u = 0 → D (D u) = u) : |D.det| = 1 := by
  have hh := shearDet (posProj t) (D.toLinearMap.comp D.toLinearMap)
    (by intro u; funext k; simp [posProj,atTime])
    (by intro u; funext k; change (atTime t (D (D u)) k,(0:R3)) = _; rw [ha]; rfl)
    (by
      intro u hu
      apply hb
      funext k
      exact congrArg (fun v : GasTuple N => (v k).1) hu)
  rw [LinearMap.det_comp,abs_mul] at hh
  change |LinearMap.det D.toLinearMap| = 1
  nlinarith [abs_nonneg (LinearMap.det D.toLinearMap)]
end P23081
