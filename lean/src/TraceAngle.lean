import TraceMeas
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

structure TraceBound (d M : ℝ) (q : TreeField) : Prop where
  meas : TreeMeas q
  pos : 0 ≤ M
  bound : TreeBound (deepDomain d) q treeRadius treeSlope treeWindow M

def TraceChildren (d t : ℝ) (x : GasTuple s) :=
  ∀ i : Fin s, ∀ᵐ w : R3, ∀ᵐ n ∂surface, attachParticle d x i w n ∈ deepDomain d (s+1) t

theorem TraceBound.angle (hb : TraceBound d M q) (ht : t ∈ Icc 0 treeWindow)
    (hw : ∀ᵐ n ∂surface, attachParticle d x i w n ∈ deepDomain d (s+1) t) :
    Integrable (traceFlux q d t x i w) surface ∧
    (∫ n, |traceFlux q d t x i w n| ∂surface) ≤ surface.real univ *
      ((1+‖(x i).2‖^2) * (M * treeCap treeRadius treeSlope t (treeEnergy x) s * treeRadius) * gasPartner w) := by
  let C := (1+‖(x i).2‖^2) * (M * treeCap treeRadius treeSlope t (treeEnergy x) s * treeRadius)
  have hm : Measurable (traceFlux q d t x i w) :=
    hb.meas.fluxMeas d i measurable_const measurable_const measurable_const measurable_id
  have hu : ∀ᵐ n ∂surface, |traceFlux q d t x i w n| ≤ C * gasPartner w := by
    filter_upwards [hw,surfaceUnit] with n h hn
    have ha := hb.bound (s+1) t ht _ h
    rw [branchEnergy d x i w n hn] at ha
    have hv := ha.trans (mul_le_mul_of_nonneg_left (capStep (zero_le_one.trans treeRadiusOne)
      (treeWindowSmall ht.2) (treeEnergy x) s w) hb.pos)
    rw [traceFlux,abs_mul]
    refine (mul_le_mul (branchFlux (x i).2 w n hn) hv (abs_nonneg _)
      (mul_nonneg (by positivity) (speed_pos _).le)).trans_eq ?_
    unfold C gasPartner
    ring
  have hi : Integrable (traceFlux q d t x i w) surface :=
    (integrable_const _).mono' hm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hu)
  refine ⟨hi,?_⟩
  rw [← smul_eq_mul,← integral_const]
  exact integral_mono_ae hi.abs (integrable_const _) hu

theorem TraceBound.velocity (hb : TraceBound d M q) (ht : t ∈ Icc 0 treeWindow)
    (hc : TraceChildren d t x) (i : Fin s) :
    Integrable (fun w => ∫ n, traceFlux q d t x i w n ∂surface) := by
  have hm : Measurable (fun z : R3 × R3 => traceFlux q d t x i z.1 z.2) :=
    hb.meas.fluxMeas d i measurable_const measurable_const measurable_fst measurable_snd
  let C := (1+‖(x i).2‖^2) * (M * treeCap treeRadius treeSlope t (treeEnergy x) s * treeRadius)
  apply ((gasPartnerInt.const_mul C).const_mul (surface.real univ)).mono'
    (hm.stronglyMeasurable.integral_prod_right' (ν := surface)).aestronglyMeasurable
  filter_upwards [hc i] with w hw
  rw [Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans (hb.angle ht hw).2

theorem TraceBound.signed (hb : TraceBound d M q) (ht : t ∈ Icc 0 treeWindow)
    (hc : TraceChildren d t x) :
    |∑ i, signedBranch d (q (s+1) t) x i| ≤
      M * treeRadius * treeRate * treeEnergy x * treeCap treeRadius treeSlope t (treeEnergy x) s := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans
    (branchSum (zero_le_one.trans treeRadiusOne) (treeWindowSmall ht.2) hb.pos d (q (s+1) t) x
      (fun i => (hc i).mono fun w hw => hw.mono fun n hn => hb.bound _ _ ht _ hn)))
  intro i _
  let C := (1+‖(x i).2‖^2) * (M * treeCap treeRadius treeSlope t (treeEnergy x) s * treeRadius)
  unfold signedBranch branchIntegral
  have hm : Measurable (fun w => ∫ n, |traceFlux q d t x i w n| ∂surface) := by
    simp only [traceFlux,abs_mul]
    exact hb.meas.absFluxMeas d i measurable_const measurable_const measurable_id
  have hi : Integrable (fun w => ∫ n, |traceFlux q d t x i w n| ∂surface) := by
    apply ((gasPartnerInt.const_mul C).const_mul (surface.real univ)).mono' hm.aestronglyMeasurable
    filter_upwards [hc i] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun n => abs_nonneg _)]
    exact (hb.angle ht hw).2
  simp_rw [← abs_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (hb.velocity ht hc i).abs hi
    (Eventually.of_forall fun _ => abs_integral_le_integral_abs))
end P23081
