import TimeKernel
open MeasureTheory Real Set Filter
namespace P23081

instance gasAnglesFinite : IsFiniteMeasure angles := by unfold angles; infer_instance

noncomputable def gasJump (v w : R3) (a : ℝ × ℝ) := shift (v-w) a.1 a.2

noncomputable def gasTerm (g l : R3 → ℝ) (v w : R3) (a : ℝ × ℝ) :=
  ‖v-w‖ * (sin a.1/2) *
    (g (v + gasJump v w a)*l (w - gasJump v w a) - g v*l w)

noncomputable def gasQ (g l : R3 → ℝ) (v : R3) :=
  ∫ w, ∫ a, gasTerm g l v w a ∂angles

theorem gasBalance (t : ℝ) (x v w : R3) (a : ℝ × ℝ) :
    gasTerm (freeCloud t x) (freeCloud t x) v w a = 0 := by
  unfold gasTerm gasJump
  rw [cloudBalance t x v w _ (elastic_energy v w a.1 a.2),sub_self,mul_zero]

theorem gasEquilibrium (t : ℝ) (x v : R3) :
    gasQ (freeCloud t x) (freeCloud t x) v = 0 := by
  simp [gasQ,gasBalance]

theorem freeDissipation (K : Kernel) (t : ℝ) (x : R3) : D K (freeCloud t x) = 0 := by
  have hz (z : Phase) : freeCloud t x (z.1.1+jump z) * freeCloud t x (z.1.2-jump z) =
      freeCloud t x z.1.1 * freeCloud t x z.1.2 :=
    cloudBalance t x _ _ _ (elastic_energy _ _ _ _)
  simp [D,hz,diss]

noncomputable def envelopeY (t : ℝ) (x v : R3) := exp (-decay t * cloudY t x v)
noncomputable def gasPartner (w : R3) := speed w * exp (-(5/16)*‖w‖^2)

theorem gasPartnerInt : Integrable gasPartner := by
  have h := gaussianMoment (by norm_num : (-3:ℝ) < 0) (by norm_num : (0:ℝ)<5/16)
  have g := gaussianMoment (by norm_num : (-3:ℝ) < 1) (by norm_num : (0:ℝ)<5/16)
  unfold gasPartner
  simpa [speed,add_mul,Pi.add_def] using h.add g

theorem decayLower {t : ℝ} (ht : t ≤ 1/16) : 5/16 ≤ decay t := by unfold decay; linarith

theorem partnerDecay {t : ℝ} (ht : t ≤ 1/16) (x w : R3) :
    envelopeY t x w ≤ exp (-(5/16)*‖w‖^2) := by
  apply Real.exp_le_exp.mpr
  have hl := decayLower ht
  unfold cloudY
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖w‖),
    mul_nonneg (show 0 ≤ decay t by linarith) (sq_nonneg ‖x-t • w‖)]

def GasBound (g : GasField) (T A : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T, ∀ x v, |g t x v| ≤ A * envelopeY t x v

theorem pairEnvelope {t : ℝ} (x v w : R3) (a : ℝ × ℝ) :
    envelopeY t x (v+gasJump v w a) * envelopeY t x (w-gasJump v w a) =
      envelopeY t x v * envelopeY t x w := by
  unfold envelopeY gasJump
  rw [← exp_add,← exp_add,← mul_add,← mul_add,cloudElastic t x v w _ (elastic_energy _ _ _ _)]
end P23081
