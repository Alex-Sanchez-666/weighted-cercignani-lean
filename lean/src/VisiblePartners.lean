import SpikeBath
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

abbrev BathPair (d : ℕ) := Vel d × Dir d
abbrev mixed (d : ℕ) : Measure (BathPair d) := volume.prod (surf d)

def visible (f : Vel d → ℝ) (v : Vel d) (a r : ℝ) (I : Set ℝ) :=
  {p : BathPair d | p.1 ∈ partner f v a r ∧ angle (v-p.1) p.2.val ∈ I}

variable {f : Vel d → ℝ} {a r c H₀ : ℝ} {I : Set ℝ}

lemma visible_meas (hf : Measurable f) (v : Vel d) (hI : MeasurableSet I) :
    MeasurableSet (visible f v a r I) :=
  (measurable_fst (partner_meas hf v a r)).inter
    ((show Measurable (fun p : BathPair d => angle (v-p.1) p.2.val) by unfold angle; fun_prop) hI)

lemma angle_volume (u : Dir d) (hI : MeasurableSet I) {x : Vel d} (hx : 0 < ‖x‖) :
    surf d {σ : Dir d | angle x σ.val ∈ I} = arcMeasure u I := by
  let k : Dir d := ⟨‖x‖⁻¹ • x,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']⟩
  rw [← cap_mass u k hI]
  congr 1; ext σ
  simp only [mem_setOf_eq,capSet,angle,arc,chord,k,real_inner_smul_left,div_eq_inv_mul]

lemma visible_measure (u : Dir d) (hf : Measurable f) (hr : 0 < r) (hI : MeasurableSet I)
    (v : Vel d) :
    mixed d (visible f v a r I) = arcMeasure u I * volume (partner f v a r) := by
  rw [Measure.prod_apply (visible_meas hf v hI),← setLIntegral_const,
    ← lintegral_indicator (partner_meas hf v a r)]
  apply lintegral_congr; intro w
  by_cases hw : w ∈ partner f v a r
  · rw [indicator_of_mem hw]
    have hx : 0 < ‖v-w‖ := hr.trans_le hw.2.2
    simpa only [visible,preimage_setOf_eq,hw,true_and] using angle_volume u hI hx
  · simp [visible,hw,preimage]

def sector (t : ℝ) := Icc t (π/2)
lemma sector_pos {t : ℝ} (h : 0 < t) (ht : t ≤ π/2) :
    0 ≤ cos t ∧ cos t < 1 := by
  refine ⟨cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],ht⟩,?_⟩
  simpa only [cos_zero] using strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (show t ∈ Icc 0 π from ⟨h.le,by linarith [pi_pos]⟩) h

lemma sector_dot {x : Vel d} (hx : 0 < ‖x‖) {t : ℝ} (ht : 0 < t)
    (σ : Dir d) (hh : angle x σ.val ∈ sector t) :
    0 ≤ ⟪x,σ.val⟫ ∧ ⟪x,σ.val⟫ ≤ cos t * ‖x‖ := by
  have h := abs_real_inner_le_norm x σ.val
  rw [unit_dir,mul_one,abs_le] at h
  have hc : cos (angle x σ.val) = ⟪x,σ.val⟫ / ‖x‖ :=
    cos_arccos ((le_div_iff₀ hx).mpr (by simpa using h.1)) ((div_le_iff₀ hx).mpr (by simpa using h.2))
  have h₁ := cos_nonneg_of_mem_Icc (show angle x σ.val ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos,hh.1],hh.2⟩)
  have h₂ := cos_le_cos_of_nonneg_of_le_pi ht.le (by linarith [hh.2,pi_pos]) hh.1
  rw [hc,le_div_iff₀ hx,zero_mul] at h₁
  rw [hc,div_le_iff₀ hx] at h₂
  exact ⟨h₁,h₂⟩

end P23081.V3

