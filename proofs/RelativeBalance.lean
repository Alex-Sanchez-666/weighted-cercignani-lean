import WeightConservation
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def cloudGap (f : GasField) (t : ℝ) (z : GasState) :=
  freeCloud t z.1 z.2 * Phi (gasSection f t z / freeCloud t z.1 z.2)

theorem freeMassInt (t : ℝ) :
    Integrable (gasSection freeCloud t) ∧ (∫ z, gasSection freeCloud t z) = 1 := by
  have hm : Measurable M := by unfold M gaussian; fun_prop
  obtain ⟨hi,he⟩ := shearProduct maxwellInt maxwellInt hm hm t
  rw [maxwellMass,one_mul] at he
  exact ⟨hi,he⟩

variable {h : R3 → ℝ} {T e A B t : ℝ} {f : GasField}
theorem CloudWindow.gapExpansion (hw : CloudWindow h T e A B f) (ht : t ∈ Icc 0 T)
    (z : GasState) :
    cloudGap f t z = kineticH f t z + (-3/2-log cloudConst)*gasSection f t z +
      (1/2)*(gasWeight t z*gasSection f t z) + gasSection freeCloud t z := by
  have hp : 0 < gasSection f t z := hw.mild.strictPos hw.time hw.small ht _ _
  have hh := freePositive t z.1 z.2
  have he : log (freeCloud t z.1 z.2) = log cloudConst-cloudY t z.1 z.2/2 := by
    rw [cloudFormula,log_mul cloudConstPos.ne' (exp_pos _).ne',log_exp]
    ring
  rw [cloudGap,Phi,log_div hp.ne' hh.ne',he,kineticH,gasWeight]
  change _ = _ + freeCloud t z.1 z.2
  field_simp
  ring

theorem CloudWindow.gapIntegral (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) :
    Integrable (cloudGap f t) ∧
    (∫ z, cloudGap f t z) = crossLog (gasSection f t) (gasSection f t) +
      (-3/2-log cloudConst) + (1/2)*(∫ z, gasWeight 0 z*gasSection f 0 z) + 1 := by
  have hi := hw.hInt ht
  have hj := (hw.sectionInt ht).const_mul (-3/2-log cloudConst)
  have hk := (hw.weightInt ht).const_mul (1/2)
  obtain ⟨hl,he⟩ := freeMassInt t
  have hh : cloudGap f t = ((kineticH f t + (fun z => (-3/2-log cloudConst)*gasSection f t z)) +
      (fun z => (1/2)*(gasWeight t z*gasSection f t z))) + gasSection freeCloud t :=
    funext (hw.gapExpansion ht)
  rw [hh]
  refine ⟨((hi.add hj).add hk).add hl,?_⟩
  rw [integral_add' ((hi.add hj).add hk) hl,integral_add' (hi.add hj) hk,
    integral_add' hi hj,integral_const_mul,integral_const_mul,hw.unitMass hp ht,mul_one,
    hw.weightConservation ht,he]
  rfl

theorem CloudWindow.relativeBalance (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (ht : t ∈ Icc 0 T) :
    gasBudget f t = (∫ z : GasState, freeCloud 0 z.1 z.2 * Phi (1+e*h z.2)) -
      ∫ z, cloudGap f t z := by
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hw.time.pos.le
  have he (z : GasState) : freeCloud 0 z.1 z.2 * Phi (1+e*h z.2) = cloudGap f 0 z := by
    have hx : f 0 z.1 z.2 = initialCloud h e z.1 z.2 := by
      simpa [duhamel,back] using hw.mild.law 0 hz z.1 z.2
    rw [cloudGap,gasSection,hx,initialCloud,mul_div_cancel_left₀ _ (freePositive _ _ _).ne']
    rfl
  simp_rw [he]
  rw [(hw.gapIntegral hp hz).2,(hw.gapIntegral hp ht).2,← hw.hTheorem ht]
  ring
end P23081
