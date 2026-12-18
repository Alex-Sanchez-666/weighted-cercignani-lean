import GapRowBound
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {a b u : ℝ}
variable {η ρ R K D H : ℝ} {S : Set (R3 × R3)}
variable {N k : ℕ}

theorem nearRestricted (hv : SpeedSeparated η x) (hη : 0 < η) (hρ : 0 ≤ ρ) (t : ℝ)
    (hs : s ≤ N) :
    (volume.restrict (Ioc 0 t)).real {r | freeTrack t x r ∉ permitted ρ s} ≤ (N:ℝ)^2 * (4*ρ/η) := by
  have he : {r | freeTrack t x r ∉ permitted ρ s} =
      ⋃ i : Fin s, ⋃ j : Fin s, nearTimes ρ t x i j := by
    ext r
    simp [permitted,allowed,nearTimes]
  have hh (i j : Fin s) : volume (nearTimes ρ t x i j) ≠ ⊤ := by
    rcases (nearTimes ρ t x i j).eq_empty_or_nonempty with h|⟨u,hu⟩
    · simp [h]
    have ha : nearTimes ρ t x i j ⊆ Icc (u-2*ρ/η) (u+2*ρ/η) := by
      intro r hr
      have hk := abs_le.mp (nearSpan hv hη hr hu)
      exact ⟨by linarith,by linarith⟩
    exact ne_top_of_le_ne_top (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono ha)
  have hf : volume {r | freeTrack t x r ∉ permitted ρ s} ≠ ⊤ := by
    rw [he]
    apply ne_top_of_le_ne_top _ (measure_iUnion_fintype_le _ _)
    exact ENNReal.sum_ne_top.mpr fun i _ => ne_top_of_le_ne_top
      (ENNReal.sum_ne_top.mpr fun j _ => hh i j) (measure_iUnion_fintype_le _ _)
  refine (ENNReal.toReal_mono hf (Measure.restrict_le_self _)).trans
    ((nearUnion hv hη hρ t).trans ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg s)
    (by exact_mod_cast hs) 2) (by positivity)

theorem clockPoint (hE : 0 ≤ E) (hD : 0 ≤ D) (hR : E ≤ R^2) (hr : r ≤ t)
    (hH : 0 ≤ H) (hK : 0 ≤ K) :
    E * (growing D E r * spatialRadius) * (H*treeRate + K) ≤
      H/2 * (spatialSlope * E * growing D E r) + R^2*spatialRadius*growing D E t*K := by
  have h₁ := growingNonneg hD E r
  have h₂ : growing D E r ≤ growing D E t := by
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr spatialSlopePos.le) hE)) hD
  have h₃ := zero_le_one.trans spatialRadiusOne
  rw [mul_add]
  apply add_le_add
  · have hh := mul_nonneg hH (mul_nonneg hE h₁)
    unfold spatialSlope; linarith
  apply mul_le_mul_of_nonneg_right _ hK
  rw [mul_comm (growing _ _ _),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hR h₃) h₂ h₁ (by positivity)

theorem clockPenalty {P : Set ℝ} {J : ℝ} (hP : MeasurableSet P)
    (hJ : (volume.restrict (Ioc 0 t)).real P ≤ J)
    (ht : t ∈ Icc 0 1) (hE : 0 ≤ E) (hD : 0 ≤ D) (hR : E ≤ R^2)
    (hH : 0 ≤ H) (hK : 0 ≤ K) {g : ℝ → ℝ}
    (hg : ∀ᵐ r ∂volume.restrict (Ioc 0 t), |g r| ≤
      E * (growing D E r * spatialRadius) * (H*treeRate + 4*K + P.indicator (fun _ => treeRate) r)) :
    |∫ r in Ioc 0 t, g r| ≤
      (H/2 + R^2*spatialRadius*(4*K+treeRate*J))*growing D E t := by
  let μ := volume.restrict (Ioc (0:ℝ) t)
  let C := R^2*spatialRadius*growing D E t
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans spatialRadiusOne))
    (growingNonneg hD _ _)
  let F := fun r => H/2 * (spatialSlope*E*growing D E r)
  have hi : Integrable F μ := (show Continuous F by unfold F growing; fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hj : Integrable (fun _ => 4*K) μ := integrable_const _
  have hk : Integrable (P.indicator (fun _ => treeRate)) μ := (integrable_const _).indicator hP
  have hh : |∫ r in Ioc 0 t, g r| ≤
      ∫ r, F r + C * (4*K + P.indicator (fun _ => treeRate) r) ∂μ := by
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (hi.add ((hj.add hk).const_mul C)) ?_)
    filter_upwards [hg,ae_restrict_mem measurableSet_Ioc] with r hr hu
    rw [add_assoc (H*treeRate)] at hr
    exact hr.trans (clockPoint hE hD hR hu.2 hH (add_nonneg (by positivity)
      (indicator_nonneg (fun _ _ => treeRateNonneg) _)))
  rw [integral_add hi (show Integrable (fun r => C * (4*K + P.indicator (fun _ => treeRate) r)) μ
      from (hj.add hk).const_mul C),integral_const_mul C,integral_add hj hk,
    integral_indicator_const _ hP,smul_eq_mul,integral_const,smul_eq_mul] at hh
  have hu : μ.real univ = t := by
    unfold μ
    rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,volume_real_Ioc,
      sub_zero,max_eq_left ht.1]
  have hf : (∫ r, F r ∂μ) = H/2 * (growing D E t-D) := by
    unfold F μ
    rw [integral_const_mul,growingTime _ _ ht.1]
  rw [hu,hf] at hh
  have hl := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_left (by positivity : 0 ≤ 4*K) ht.2)
    (mul_le_mul_of_nonneg_right hJ treeRateNonneg)) hC
  unfold C at hh hl
  unfold μ at hh
  linarith [mul_nonneg hH hD]
end P23081
