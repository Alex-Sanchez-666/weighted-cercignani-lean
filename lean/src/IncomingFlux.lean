import FluxMeasurable
open MeasureTheory Real Set Filter
namespace P23081
variable {h : R3 → ℝ} {T e A B d t : ℝ} {f : GasField} {s : ℕ}

noncomputable def fluxScale (d : ℝ) (s : ℕ) := envelopeFactor d (3/2) * treeRadius^(s+1)

theorem fluxScaleNonneg (d : ℝ) (s : ℕ) : 0 ≤ fluxScale d s := by
  have hr := zero_le_one.trans treeRadiusOne
  unfold fluxScale envelopeFactor
  positivity

theorem CloudWindow.incomingPoint (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (ht : t ∈ Icc 0 treeWindow) (x : GasTuple s) :
    |incomingSeries f d s t x| ≤ envelopeFactor d (3/2) *
      treeCap treeRadius treeSlope t (treeEnergy x) s :=
  hf.incomingBound hd (fun _ _ => univ) treeWindow s t ht x (mem_univ _)

theorem CloudWindow.inFluxLe (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (ht : t ∈ Icc 0 treeWindow) (x : GasTuple s) (i : Fin s) (w n : R3) (hn : ‖n‖ = 1) :
    |inFlux f d t x i w n| ≤ (1+‖(x i).2‖^2) * fluxScale d s * gasPartner w := by
  have hr := zero_le_one.trans treeRadiusOne
  have hm : 0 ≤ envelopeFactor d (3/2) := by unfold envelopeFactor; positivity
  have hu := hf.incomingPoint hd ht (attachParticle d x i w n)
  rw [branchEnergy d x i w n hn] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_left
    (capStep hr (treeWindowSmall ht.2) (treeEnergy x) s w) hm)
  have ha := hv.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (capCeiling ht.2 x) hr) (exp_pos _).le) hm)
  rw [inFlux,abs_mul]
  refine (mul_le_mul (branchFlux (x i).2 w n hn) ha (abs_nonneg _)
    (mul_nonneg (by positivity) (speed_pos _).le)).trans_eq ?_
  unfold fluxScale gasPartner
  ring

theorem CloudWindow.fluxAngleInt (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (ht : t ∈ Icc 0 treeWindow) (x : GasTuple s) (i : Fin s) (w : R3) :
    Integrable (inFlux f d t x i w) surface := by
  have hm : Measurable (inFlux f d t x i w) :=
    hf.fluxMeas hd i measurable_const measurable_const measurable_const measurable_id
  exact (integrable_const _).mono' hm.aestronglyMeasurable (surfaceUnit.mono fun n hn => by
    rw [Real.norm_eq_abs]; exact hf.inFluxLe hd ht x i w n hn)

theorem CloudWindow.fluxVelocityInt (hf : CloudWindow h T e A B f) (hd : 0 < d)
    (ht : t ∈ Icc 0 treeWindow) (x : GasTuple s) :
    FluxIntegrable d (incomingSeries f d (s+1) t) x := by
  intro i
  let C := (1+‖(x i).2‖^2) * fluxScale d s
  have hm : Measurable (fun w : R3 => ∫ n, |inFlux f d t x i w n| ∂surface) := by
    simp only [inFlux,abs_mul]
    exact hf.absFluxMeas hd i measurable_const measurable_const measurable_id
  simp_rw [← abs_mul]
  apply ((gasPartnerInt.const_mul C).const_mul (surface.real univ)).mono' hm.aestronglyMeasurable
  filter_upwards with w
  change ‖∫ n, |inFlux f d t x i w n| ∂surface‖ ≤ surface.real univ * (C * gasPartner w)
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun n => abs_nonneg _),
    ← smul_eq_mul,← integral_const]
  exact integral_mono_ae (hf.fluxAngleInt hd ht x i w).abs (integrable_const _)
    (surfaceUnit.mono fun n hn => hf.inFluxLe hd ht x i w n hn)
end P23081
