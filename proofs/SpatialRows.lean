import SpatialChild
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {l c U E : ℝ} {y : GasTuple s}
variable {D : ℝ}

theorem spatialRow (x : GasTuple s) (i : Fin s) {g : R3 → R3 → ℝ} (hD : 0 ≤ D)
    (hg : ∀ᵐ w, ∀ᵐ n ∂surface,
      |g w n| ≤ |inner ℝ ((x i).2-w) n| * (D * exp (-(5/16)*‖w‖^2))) :
    |∫ w, ∫ n, g w n ∂surface| ≤ (1+‖(x i).2‖^2) * D * treeRate := by
  let C := (1+‖(x i).2‖^2)*D
  have he : C * treeRate = ∫ w, surface.real univ * (C * gasPartner w) := by
    rw [integral_const_mul,integral_const_mul,treeRate]; ring
  refine abs_integral_le_integral_abs.trans (le_trans ?_ he.ge)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((gasPartnerInt.const_mul C).const_mul _)
  filter_upwards [hg] with w hw
  rw [← smul_eq_mul,← integral_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _) ?_)
  filter_upwards [hw,surfaceUnit] with n hh hn
  refine hh.trans ((mul_le_mul_of_nonneg_right (branchFlux (x i).2 w n hn)
    (by positivity : 0 ≤ D * exp (-(5/16)*‖w‖^2))).trans_eq ?_)
  unfold C gasPartner
  ring

theorem spatialRows (x : GasTuple s) {g : Fin s → R3 → R3 → ℝ} (hD : 0 ≤ D)
    (hg : ∀ i, ∀ᵐ w, ∀ᵐ n ∂surface,
      |g i w n| ≤ |inner ℝ ((x i).2-w) n| * (D * exp (-(5/16)*‖w‖^2))) :
    |∑ i, ∫ w, ∫ n, g i w n ∂surface| ≤ treeEnergy x * D * treeRate := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    fun i _ => spatialRow x i hD (hg i)).trans_eq ?_)
  rw [← Finset.sum_mul,← Finset.sum_mul,treeEnergy]

theorem spatialSigned (hd : 0 ≤ d) (ht : t ∈ Icc 0 spatialWindow)
    (hl : l ∈ Icc 0 (3/2:ℝ)) (hm : 0 ≤ M)
    (hp : ∀ i, ∀ᵐ w, ∀ᵐ n ∂surface, |p (s+1) t (attachParticle d x i w n)| ≤
      growing (blended l M t (attachParticle d x i w n)) (treeEnergy (attachParticle d x i w n)) t) :
    |∑ i, signedBranch d (p (s+1) t) x i| ≤
      treeEnergy x * (growing (blended l M t x) (treeEnergy x) t * spatialRadius) * treeRate := by
  refine spatialRows x (mul_nonneg (growingNonneg (blendedNonneg hl.1 hm _ _) _ _)
    (zero_le_one.trans spatialRadiusOne)) (g := fun i w n => traceFlux p d t x i w n) ?_
  intro i
  filter_upwards [hp i] with w hw
  filter_upwards [hw,surfaceUnit] with n h hn
  rw [traceFlux,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.trans (blendedChild hd ht hl hm hn x i w)) (abs_nonneg _)

theorem growingTime (D E : ℝ) (ht : 0 ≤ t) :
    (∫ r in Ioc 0 t, spatialSlope*E*growing D E r) = growing D E t - D := by
  have hh (r : ℝ) : HasDerivAt (growing D E) (spatialSlope*E*growing D E r) r := by
    have he : HasDerivAt (fun a => spatialSlope*a*E) (spatialSlope*E) r := by
      simpa using (((hasDerivAt_id' r).const_mul spatialSlope).mul_const E)
    convert he.exp.const_mul D using 1
    unfold growing; ring
  rw [← intervalIntegral.integral_of_le ht]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
    (fun r _ => hh r) ((show Continuous (fun r => spatialSlope*E*growing D E r) by
      unfold growing; fun_prop).intervalIntegrable _ _)
  simpa [growing] using hi

theorem spatialIntegral (hD : 0 ≤ D) (he : 0 ≤ E) (ht : 0 ≤ t)
    {g : ℝ → ℝ} (hg : ∀ᵐ r ∂volume.restrict (Ioc 0 t),
      |g r| ≤ E * (growing D E r * spatialRadius) * treeRate) :
    |∫ r in Ioc 0 t, g r| ≤ (growing D E t - D)/2 := by
  rw [← growingTime D E ht,div_eq_mul_one_div,← integral_mul_const]
  have hi : Continuous (fun r => spatialSlope*E*growing D E r * (1/2)) := by unfold growing; fun_prop
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_)
  filter_upwards [hg] with r hr
  refine hr.trans ?_
  unfold spatialSlope
  linarith [mul_nonneg he (growingNonneg hD E r)]
end P23081
