import GasDifference
open MeasureTheory Real Set Filter Topology
namespace P23081

noncomputable def gasRadius := 3*cloudConst
theorem gasRadiusPos : 0 < gasRadius := mul_pos (by norm_num) cloudConstPos

structure GasTime (T : ℝ) : Prop where
  pos : 0 < T
  small : T ≤ 1/16
  rate : 2*gasRate T*gasRadius ≤ 1/2

theorem gasTimeExists : ∃ U : ℝ, 0 < U ∧ ∀ T ∈ Ioc 0 U, GasTime T := by
  have hr : Tendsto (fun t => 2*gasRate t*gasRadius) (𝓝 0) (𝓝 0) := by
    simpa using (gasRateSmall.const_mul 2).mul_const gasRadius
  have he := (hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/16))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ/2, by positivity, fun t ht => ?_⟩
  have hu := hd (y := t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]; linarith [ht.2])
  exact ⟨ht.1,hu.2.le,hu.1.le⟩

noncomputable def gasPlus (g : GasField) : GasField := fun t x v => max (g t x v) 0
noncomputable def gasStep (h : R3 → ℝ) (e T : ℝ) (g : GasField) : GasField :=
  fun t x v => if t ∈ Icc 0 T then initialCloud h e (back t 0 x v) v +
    duhamel (gasPlus g) (gasPlus g) t x v else 0

variable {T A D e : ℝ} {g l : GasField} {h : R3 → ℝ}
theorem GasControl.plus (hg : GasControl g T A) : GasControl (gasPlus g) T A := by
  refine ⟨hg.pos, Measurable.max hg.meas measurable_const, fun t ht x v => ?_⟩
  have hu := hg.bound t ht x v
  unfold gasPlus
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans hu) ((abs_nonneg _).trans hu)

theorem gasSub (hg : GasMeas g) (hl : GasMeas l) (hd : 0 ≤ D) (hb : GasBound (g-l) T D) :
    GasControl (g-l) T D := ⟨hd,Measurable.sub hg hl,hb⟩

theorem gasStepControl (ht : GasTime T) (hm : Measurable h) (he : ∀ v, |e*h v| ≤ 1/2)
    (hg : GasControl g T gasRadius) : GasControl (gasStep h e T g) T gasRadius := by
  have hp := hg.plus
  refine ⟨gasRadiusPos.le, ?_, ?_⟩
  · unfold GasMeas gasStep
    apply Measurable.ite (measurable_fst measurableSet_Icc) _ measurable_const
    apply Measurable.add _ (duhamelMeas hp.meas hp.meas)
    unfold initialCloud perturb
    have hf : Continuous (fun z : GasPoint => freeCloud 0 (back z.1 0 z.2.1 z.2.2) z.2.2) := by
      unfold freeCloud back M gaussian
      fun_prop
    exact hf.measurable.mul (measurable_const.add (measurable_const.mul (hm.comp measurable_snd.snd)))
  intro t hu x v
  rw [gasStep,if_pos hu]
  have hb := duhamelBound hp.pos hp.pos hp.bound hp.bound ht.small t hu x v
  refine (abs_add_le _ _).trans ((add_le_add (initialTransportBound he t hu x v) hb).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have hc := mul_le_mul_of_nonneg_right ht.rate gasRadiusPos.le
  have hd : gasRadius = 3*cloudConst := rfl
  linarith [gasRadiusPos]

theorem gasStepDiff (ht : GasTime T) (hg : GasControl g T gasRadius)
    (hl : GasControl l T gasRadius) (hd : 0 ≤ D) (hb : GasBound (g-l) T D) :
    GasBound (gasStep h e T g - gasStep h e T l) T (D/2) := by
  have hs : GasControl (gasPlus g-gasPlus l) T D := by
    apply gasSub hg.plus.meas hl.plus.meas hd
    intro t hu x v
    exact (abs_max_sub_max_le_abs _ _ 0).trans (hb t hu x v)
  intro t hu x v
  simp only [Pi.sub_apply,gasStep,if_pos hu,add_sub_add_left_eq_sub]
  refine (duhamelDiff hg.plus hl.plus hs ht.small t hu x v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith [mul_le_mul_of_nonneg_right ht.rate hd]
end P23081
