import ShellForm
open MeasureTheory Real Set Metric
namespace P23081

noncomputable def plateau : ContDiffBump (1/2:ℝ) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩

theorem plateauSupport : Function.support (⇑plateau) ⊆ Ioo (0:ℝ) 1 := by
  rw [plateau.support_eq]
  intro x hx
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hx
  change -(1/2:ℝ) < _ ∧ _ < 1/2 at hx
  constructor <;> linarith [hx.1,hx.2]

noncomputable def band (R a b : ℝ) : Set R3 :=
  ball 0 (√(R^2+b)) \ closedBall 0 (√(R^2+a))

theorem memBand {R a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (x : R3) :
    x ∈ band R a b ↔ ‖x‖^2 - R^2 ∈ Ioo a b := by
  have hb := ha.trans hab.le
  simp only [band,mem_diff,mem_ball,mem_closedBall,dist_zero_right,not_le,mem_Ioo]
  have e := Real.sq_sqrt (show 0 ≤ R^2+a by positivity)
  have f := Real.sq_sqrt (show 0 ≤ R^2+b by positivity)
  have g := Real.sqrt_nonneg (R^2+a)
  have j := Real.sqrt_nonneg (R^2+b)
  have k := norm_nonneg x
  constructor <;> rintro ⟨h,i⟩ <;> constructor <;> nlinarith

theorem annBand (R : ℝ) : ann R = band R 0 1 := by
  ext x
  exact (memBand le_rfl zero_lt_one x).symm

theorem bandMeas (R a b : ℝ) : MeasurableSet (band R a b) :=
  measurableSet_ball.diff measurableSet_closedBall

theorem bandFinite (R a b : ℝ) : volume (band R a b) ≠ ⊤ :=
  (measure_mono (show band R a b ⊆ ball (0:R3) (√(R^2+b)) from diff_subset) |>.trans_lt measure_ball_lt_top).ne

theorem bandVolume {R a b : ℝ} (hr : 1 ≤ R) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (b-a)*R*(π*4/3) ≤ volume.real (band R a b) ∧
    volume.real (band R a b) ≤ 4*(b-a)*R*(π*4/3) := by
  let l := √(R^2+a)
  let u := √(R^2+b)
  have h₁ : l^2 = R^2+a := Real.sq_sqrt (by positivity)
  have h₂ : u^2 = R^2+b := Real.sq_sqrt (by nlinarith)
  have hl : 0 ≤ l := Real.sqrt_nonneg _
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have h₃ : R ≤ l := by nlinarith
  have h₄ : l < u := by nlinarith
  have h₅ : u ≤ 2*R := by nlinarith
  have he : volume.real (band R a b) = (u^3-l^3)*(π*4/3) := by
    rw [band,measureReal_diff (closedBall_subset_ball h₄) measurableSet_closedBall
      measure_ball_lt_top.ne,Measure.real,Measure.real,
      EuclideanSpace.volume_ball_fin_three,EuclideanSpace.volume_closedBall_fin_three]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hl,ENNReal.toReal_ofReal hu,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
    unfold u l
    ring
  have ht : u^2-l^2 = b-a := by linarith
  have hlow : (b-a)*R ≤ u^3-l^3 := by
    rw [← ht]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr (show l^2 ≤ u^2 by nlinarith)),
      mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h₄.le)]
  have hhigh : u^3-l^3 ≤ 4*(b-a)*R := by
    rw [← ht]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₅) (sub_nonneg.mpr (show l^2 ≤ u^2 by nlinarith)),
      mul_nonneg (sub_nonneg.mpr h₄.le) (show 0 ≤ u^2+u*l-l^2 by nlinarith)]
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right hlow (by positivity),mul_le_mul_of_nonneg_right hhigh (by positivity)⟩
end P23081
