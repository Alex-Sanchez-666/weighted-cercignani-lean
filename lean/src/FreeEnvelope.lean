import SeriesReadings
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t L : ℝ} {f : GasField}

noncomputable def freeLog (t : ℝ) (z : GasState) := log (gasSection freeCloud t z)
noncomputable def freeEnvelope (d t L : ℝ) (z : Cloud) :=
  ENNReal.ofReal (exp (particleSum (freeLog t) z + count z * log L)) * (accept (d^2)⁻¹ d)⁻¹

theorem freeLogSum (t : ℝ) (z : Cloud) :
    particleSum (freeLog t) z = count z * (log cloudConst+1/2) - particleSum (gasWeight t) z / 2 := by
  have he (x : GasState) : freeLog t x = (log cloudConst+1/2) - gasWeight t x / 2 := by
    rw [freeLog,gasSection,cloudFormula,log_mul cloudConstPos.ne' (exp_pos _).ne',log_exp,gasWeight]
    ring
  simp only [particleSum,he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,count,← Finset.sum_div]

theorem CloudWindow.startEnvelope (hw : CloudWindow h T e A B f)
    (hl : 0 < L) (hb : ∀ v, perturb h e v ≤ L) (z : Cloud) (d : ℝ) :
    startWeight f d z ≤ freeEnvelope d 0 L z := by
  rw [startWeight,Pi.mul_apply,freeEnvelope]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    (indicator_le_self (noOverlap d) (fun _ => (accept (d^2)⁻¹ d)⁻¹) z)
  have hh (x : GasState) : log (gasSection f 0 x) ≤ freeLog 0 x + log L := by
    have hp : 0 < gasSection f 0 x := hw.mild.strictPos hw.time hw.small
      (left_mem_Icc.mpr hw.time.pos.le) _ _
    rw [freeLog,← log_mul (show gasSection freeCloud 0 x ≠ 0 from (freePositive _ _ _).ne') hl.ne']
    apply log_le_log hp
    simp only [gasSection,hw.atZero,freeCloud,zero_smul,sub_zero]
    exact mul_le_mul_of_nonneg_left (hb _) (mul_pos (Mpos _) (Mpos _)).le
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh (z.2.1 i,z.2.2 i))).trans_eq ?_
  simp [Finset.sum_add_distrib,particleSum,count]

theorem freeEnvelopePath {z u : Cloud} (hd : 0 < d) (hp : ParticlePath d 0 z t u) (L : ℝ) :
    freeEnvelope d 0 L z ≤ freeEnvelope d t L u := by
  have hn : count u = count z := by rw [count,count,hp.countEq]
  unfold freeEnvelope
  refine mul_le_mul_right' ?_ (accept (d^2)⁻¹ d)⁻¹
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp,freeLogSum,freeLogSum,hn]
  linarith [hp.virial hd.le]
end P23081
