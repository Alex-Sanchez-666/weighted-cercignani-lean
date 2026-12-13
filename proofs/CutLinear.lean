import AngularCut
open MeasureTheory Real Set Filter
namespace P23081
noncomputable def pairIncrement (g : R3 → ℝ) (p : PairState) :=
  g p.2.1 + g p.2.2 - g p.1.1 - g p.1.2

noncomputable def cutTest (K : Kernel) (d : ℝ) (g : R3 → ℝ) (p : PairState) :=
  pairFactor K d p * (-(g p.1.1)*pairIncrement g p)

noncomputable def linearPairing (K : Kernel) (d : ℝ) (g : R3 → ℝ) :=
  ∫ z, cutWeight K d z * (-(g z.1.1)*inc g z) ∂base

noncomputable def cutForm (K : Kernel) (d : ℝ) (g : R3 → ℝ) :=
  ∫ z, cutWeight K d z * (inc g z^2/4) ∂base

theorem cutTestMeas (K : Kernel) (d : ℝ) {g : R3 → ℝ} (hg : Measurable g) :
    Measurable (cutTest K d g) := by
  unfold cutTest pairIncrement
  have := factorMeas K d
  fun_prop

theorem cutPull (K : Kernel) (d : ℝ) (g : R3 → ℝ) :
    (fun z => hardWeight z*cutTest K d g (pairMap z)) =ᵐ[base]
      fun z => cutWeight K d z * (-(g z.1.1)*inc g z) := by
  filter_upwards [factorPull K d] with z hz
  rw [cutTest,← mul_assoc,hz]
  rfl

theorem symCutTest (K : Kernel) (d : ℝ) (g : R3 → ℝ) (z : Phase) :
    symTest (cutTest K d g) (pairMap z) = pairFactor K d (pairMap z)*inc g z^2 := by
  have he (p) : exchange (relabel p) = relabel (exchange p) := rfl
  simp only [symTest,cutTest,he,factorLabels,factorSwap]
  change _ = pairFactor K d (pairMap z)*pairIncrement g (pairMap z)^2
  simp only [pairIncrement,exchange,relabel,Prod.fst_swap,Prod.snd_swap]
  ring

theorem cutLinearInt (K : Kernel) {d : ℝ} (hd : 0 < d) {g : R3 → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun z => cutWeight K d z * (-(g z.1.1)*inc g z)) base := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg
  simp only [Real.norm_eq_abs] at hC
  have hn := (abs_nonneg _).trans (hC 0)
  have hi := cutWeightInt K hd
  have hm : Measurable (fun z : Phase => -(g z.1.1)*inc g z) := by
    have hj := jump_meas
    unfold inc
    fun_prop
  apply (hi.abs.mul_const (C*(4*C))).mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards with z
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_neg]
  have hb : |inc g z| ≤ 4*C := by
    unfold inc
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hC z.1.1)),(abs_le.mp (hC z.1.2)),
      (abs_le.mp (hC (z.1.1+jump z))),(abs_le.mp (hC (z.1.2-jump z)))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hC _) hb (abs_nonneg _) hn) (abs_nonneg _)

theorem cutIdentity (K : Kernel) {d : ℝ} (hd : 0 < d) {g : R3 → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    linearPairing K d g = cutForm K d g := by
  have hm := cutTestMeas K d hg.measurable
  have hi := (pairIntegrable hm).mpr ((cutLinearInt K hd hg hc).congr (cutPull K d g).symm)
  have he := hardSphereSymmetry.average hm hi
  have hs : Measurable (symTest (cutTest K d g)) :=
    (hm.add (hm.comp exchangeMeas)).add
      ((hm.comp relabelMeas).add (hm.comp (exchangeMeas.comp relabelMeas)))
  rw [pairIntegral hs,pairIntegral hm,integral_congr_ae (cutPull K d g)] at he
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  unfold linearPairing cutForm
  rw [← he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [factorPull K d] with z hz
  rw [symCutTest,← mul_assoc,hz]
  ring
end P23081
