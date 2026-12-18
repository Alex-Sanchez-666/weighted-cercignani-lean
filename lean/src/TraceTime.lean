import TraceAngle
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem TraceBound.time (hb : TraceBound d M q) (ht : t ≤ treeWindow)
    (hy : DeepTrack d t x Y L) :
    IntegrableOn (fun r => ∑ i, signedBranch d (q (s+1) r) (Y r) i) (Ioc 0 t) ∧
    |fluxAlong d t Y q| ≤ M/2 * treeCap treeRadius treeSlope t (treeEnergy x) s := by
  have hr := zero_le_one.trans treeRadiusOne
  have he := treeEnergyNonneg x
  have ha : ∀ᵐ r ∂volume.restrict (Ioc 0 t),
      |∑ i, signedBranch d (q (s+1) r) (Y r) i| ≤
        M * treeRadius * treeRate * treeEnergy x * treeCap treeRadius treeSlope r (treeEnergy x) s := by
    filter_upwards [hy.children,ae_restrict_mem measurableSet_Ioc] with r hc hu
    rw [← show treeEnergy (Y r) = treeEnergy x from (hy.segments.balance.2.1 r ⟨hu.1.le,hu.2⟩).kinetic.symm]
    exact hb.signed ⟨hu.1.le,hu.2.trans ht⟩ hc
  constructor
  · have hi : Continuous (fun r => M * treeRadius * treeRate * treeEnergy x *
        treeCap treeRadius treeSlope r (treeEnergy x) s) := by unfold treeCap decay; fun_prop
    apply (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono'
      (hb.meas.signedMeas d measurable_id hy.segments.balance.1).aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using ha
  by_cases ht0 : 0 ≤ t
  · unfold fluxAlong
    refine abs_integral_le_integral_abs.trans ((branchTime hr
      (show 2*treeRadius*treeRate ≤ treeSlope from le_add_of_nonneg_left zero_le_one)
      ht0 hb.pos he s (ha.mono fun _ h => ⟨abs_nonneg _,h⟩)).trans ?_)
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (treeCapNonneg hr _ _ _ _))
      (div_nonneg hb.pos (by norm_num))
  simp only [fluxAlong,Ioc_eq_empty_of_le (le_of_not_ge ht0),setIntegral_empty,abs_zero]
  exact mul_nonneg (div_nonneg hb.pos (by norm_num)) (treeCapNonneg hr _ _ _ _)

theorem TraceBound.fluxSub {N : ℝ} (hp : TraceBound d M p) (he : TraceBound d N (p-q))
    (ht : t ≤ treeWindow) (hy : DeepTrack d t x Y L) :
    fluxAlong d t Y p - fluxAlong d t Y q = fluxAlong d t Y (p-q) := by
  suffices h : fluxAlong d t Y p - fluxAlong d t Y (p-q) = fluxAlong d t Y q by linarith
  unfold fluxAlong
  rw [← integral_sub (hp.time ht hy).1 (he.time ht hy).1]
  apply integral_congr_ae
  filter_upwards [hy.children,ae_restrict_mem measurableSet_Ioc] with r hc hu
  have hr : r ∈ Icc 0 treeWindow := ⟨hu.1.le,hu.2.trans ht⟩
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ w, ∫ n, traceFlux p d r (Y r) i w n ∂surface) - (∫ w, ∫ n, traceFlux (p-q) d r (Y r) i w n ∂surface) = _
  rw [← integral_sub (hp.velocity hr hc i) (he.velocity hr hc i)]
  apply integral_congr_ae
  filter_upwards [hc i] with w hw
  rw [← integral_sub (hp.angle hr hw).1 (he.angle hr hw).1]
  apply integral_congr_ae
  filter_upwards with n
  simp only [traceFlux,Pi.sub_apply,mul_sub,sub_sub_cancel]
end P23081
