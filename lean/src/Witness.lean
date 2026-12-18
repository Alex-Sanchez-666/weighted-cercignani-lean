import Smooth
open MeasureTheory Set
open scoped ContDiff
namespace P23081
abbrev Six := Fin 6 → ℝ
noncomputable def vec (a b c d e f : ℝ) : Six := ![a,b,c,d,e,f]
noncomputable def v (k x : ℝ) : Six :=
  vec 1 ((x-1)^2) (x^(k-2)) ((x-1)^2*x^(k-2)) (x^k) ((x-1)^2*x^k)

theorem regular (k x : ℝ) (hx : 0 < x) : ContDiffAt ℝ ∞ (v k) x := by
  have hr : ContDiffAt ℝ ∞ (fun t : ℝ => (t-1)^2) x :=
    (contDiffAt_id.sub contDiffAt_const).pow 2
  have hp (q : ℝ) : ContDiffAt ℝ ∞ (fun t : ℝ => t^q) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact contDiffAt_const (c := (1:ℝ))
  · exact hr
  · exact hp _
  · exact hr.mul (hp _)
  · exact hp _
  · exact hr.mul (hp _)

theorem decompose (m : Six →L[ℝ] ℝ) :
    ∃ A B C D E F : ℝ, ∀ a b c d e f : ℝ,
    m (vec a b c d e f) = A*a+B*b+C*c+D*d+E*e+F*f := by
  let z : Fin 6 → Six := fun i => Pi.single i (1:ℝ)
  refine ⟨m (z 0),m (z 1),m (z 2),m (z 3),m (z 4),m (z 5),?_⟩
  intro a b c d e f
  have he : vec a b c d e f =
      a • z 0 + b • z 1 + c • z 2 + d • z 3 + e • z 4 + f • z 5 := by
    ext i
    fin_cases i <;> simp [vec,z]
  rw [he]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

noncomputable def c₃ (k : ℝ) : ℝ := if k = 1 then -1 else if k = 2 then 0 else 1
noncomputable def c₄ (k : ℝ) : ℝ := if k = 0 then 0 else if k = 3 then 3 else 1

theorem witness (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (k : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.support g ⊆ Ioo (2:ℝ) 3 ∧
      Integrable (fun x => g x • v k x) μ ∧
      (∫ x, g x • v k x ∂μ) = vec 0 0 (c₃ k) 0 (c₄ k) 0 := by
  apply smoothRange μ (v k) (regular k)
  intro m hm
  obtain ⟨A,B,C,D,E,F,h⟩ := decompose m
  have hr : Relation 2 3 k A B C D E F := by
    intro x hx
    have he := hm x hx
    rw [v,h] at he
    linear_combination he
  have hs := slope (by norm_num) (by norm_num) hr
  rw [h]
  by_cases h0 : k = 0
  · subst k; norm_num [c₃,c₄]; linarith
  by_cases h1 : k = 1
  · subst k; norm_num [c₃,c₄]; linarith
  by_cases h2 : k = 2
  · subst k; norm_num [c₃,c₄]; linarith
  by_cases h3 : k = 3
  · subst k; norm_num [c₃,c₄]; linarith
  obtain ⟨hc,he⟩ := algebra (by norm_num) (by norm_num) hr h0 h1 h2 h3
  simp [hc,he]

end P23081
