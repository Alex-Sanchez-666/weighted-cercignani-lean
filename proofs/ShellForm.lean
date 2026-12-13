import Convolution
open MeasureTheory Real Set Filter Topology
open scoped NNReal ContDiff
namespace P23081

noncomputable def ann (R : ℝ) := {x : R3 | ‖x‖^2-R^2 ∈ Ioo (0:ℝ) 1}

theorem annMeas (R : ℝ) : MeasurableSet (ann R) :=
  (show Continuous (fun x : R3 => ‖x‖^2-R^2) by fun_prop).measurable measurableSet_Ioo

theorem shellSmooth {ψ : ℝ → ℝ} (hs : ContDiff ℝ ∞ ψ) (R : ℝ) :
    ContDiff ℝ ∞ (shell ψ R) := hs.comp ((contDiff_id.norm_sq ℝ).sub contDiff_const)

theorem shellCompact {ψ : ℝ → ℝ} (hh : Function.support ψ ⊆ Ioo (0:ℝ) 1) (R : ℝ) :
    HasCompactSupport (shell ψ R) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:R3) (|R|+1))
  intro x hx
  by_contra he
  have hu : ‖x‖^2-R^2 ∈ Ioo (0:ℝ) 1 := hh he
  apply hx
  rw [Metric.mem_closedBall,dist_zero_right]
  nlinarith [hu.2,sq_abs R,abs_nonneg R]

theorem shellBoundIntegral {K : Kernel} {ν : ℝ} (ha : AngularGrowth K ν) (hn : 0 ≤ ν)
    {ψ : ℝ → ℝ} (hs : ContDiff ℝ ∞ ψ) (hh : Function.support ψ ⊆ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, quadraticForm K (shell ψ R) ≤
      C * (∫ x in ann R, M x * speed x^(K.γ+ν)) := by
  have hc : HasCompactSupport ψ := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1))
    intro x hx
    by_contra he
    exact hx (Ioo_subset_Icc_self (hh he))
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  obtain ⟨H,hH⟩ := hc.exists_bound_of_continuous hs.continuous
  simp only [Real.norm_eq_abs] at hH
  obtain ⟨A,hA,h₁⟩ := angularShell ha hl hH
  obtain ⟨B,hB,h₂⟩ := partnerBound ν (show -3 < K.γ+ν by linarith [K.soft])
  refine ⟨2*(A*B),by positivity,?_⟩
  intro R
  obtain ⟨T,hT⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (shellCompact hh R)
    (shellSmooth hs R) (by simp)
  have hd : LipschitzWith T (fun x : R3 => blade ψ R ‖x‖) := hT
  have hi := densityInt K _ (localInt K hd).1
  have he := localize K hd
  haveI : SFinite angles := by unfold angles; infer_instance
  unfold base at hi
  rw [speedIntegral,base,integral_prod _ hi,integral_prod _ hi.integral_prod_left] at he
  apply he.trans
  rw [mul_assoc (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← integral_indicator (annMeas R),← integral_const_mul]
  apply integral_mono_of_nonneg _
    (((weightInt (K.γ+ν)).indicator (annMeas R)).const_mul (A*B))
  · filter_upwards with x
    change (∫ y, anglePart K ψ R x y) ≤ _
    by_cases hx : x ∈ ann R
    · rw [indicator_of_mem hx]
      have hm := Mpos x
      apply (integral_mono_of_nonneg _ ((h₂ x).1.const_mul (A*M x))
        (Eventually.of_forall (fun y => h₁ R x y))).trans
      · rw [integral_const_mul]
        apply (mul_le_mul_of_nonneg_left (h₂ x).2 (mul_pos hA hm).le).trans
        exact le_of_eq (by ring)
      · exact Eventually.of_forall (fun y => integral_nonneg (fun _ => radialTermPos _ _ _))
    rw [indicator_of_notMem hx,mul_zero]
    have hz : blade ψ R ‖x‖ = 0 := by
      by_contra h
      exact hx (hh h)
    simp [anglePart,radialTerm,localDiff,hz]
  · exact Eventually.of_forall (fun _ => integral_nonneg (fun _ =>
      integral_nonneg (fun _ => radialTermPos _ _ _)))
end P23081
