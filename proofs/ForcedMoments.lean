import SphereMain
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {p : R3 → ℝ} {m L : ℝ}
noncomputable def variationMoment (p : R3 → ℝ) (q : ℝ) :=
  ∫ x, M x*(p x-1)*speed x^q

theorem RatioClass.deltaInt (hp : RatioClass m L p) {u : R3 → ℝ} (hu : Continuous u) :
    Integrable (fun x => M x*(p x-1)*u x) := by
  have hm : Continuous M := by unfold M gaussian; fun_prop
  apply ((hm.mul (hp.smooth.continuous.sub continuous_const)).mul hu).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hp.compact
  intro x hx
  have he : p x-1 = 0 := not_ne_iff.mp (fun hn => hx (subset_tsupport _ hn))
  simp [he]

theorem speedPowerContinuous (q : ℝ) : Continuous (fun x => speed x ^ q) :=
  (show Continuous speed by unfold speed; fun_prop).rpow_const (fun x => Or.inl (speed_pos x).ne')

theorem variationZero (hf : FixedMoments (fun x => M x*p x)) : variationMoment p 0 = 0 := by
  unfold variationMoment
  simpa [mul_sub] using hf.1

theorem forcedOne (hp : RatioClass m L p) (hf : FixedMoments (fun x => M x*p x))
    (hw : FixedWeightedEnergy (-1) (fun x => M x*p x)) :
    variationMoment p 1 + variationMoment p (-1) = 0 := by
  have hi := hp.deltaInt (speedPowerContinuous 1)
  have hj := hp.deltaInt (speedPowerContinuous (-1))
  have hk := hp.deltaInt (speedPowerContinuous 0)
  have he : variationMoment p 1 + variationMoment p (-1) - 2*variationMoment p 0 =
      ∫ x, (M x*p x-M x)*(‖x‖^2*speed x^(-1:ℝ)) := by
    unfold variationMoment
    have hab := integral_sub (hi.add hj) (hk.const_mul 2)
    simp only [Pi.add_apply] at hab
    rw [← integral_add hi hj,← integral_const_mul,← hab]
    apply integral_congr_ae
    filter_upwards with x
    have hx := (speed_pos x).ne'
    rw [rpow_one,rpow_zero,rpow_neg_one,show ‖x‖ = speed x-1 by simp [speed]]
    field_simp
    ring
  rw [variationZero hf,show (∫ x, (M x*p x-M x)*(‖x‖^2*speed x^(-1:ℝ))) = 0 from hw] at he
  linarith

theorem forcedThree (hp : RatioClass m L p) (hf : FixedMoments (fun x => M x*p x))
    (hw : FixedWeightedEnergy 1 (fun x => M x*p x)) :
    variationMoment p 3 = 3*variationMoment p 1 := by
  have hi := hp.deltaInt (speedPowerContinuous 3)
  have hj := hp.deltaInt (speedPowerContinuous 1)
  have hk := hp.deltaInt (speedPowerContinuous 0)
  have hu := hp.deltaInt (show Continuous (fun x : R3 => ‖x‖^2) by fun_prop)
  have hv : (∫ x, M x*(p x-1)*‖x‖^2) = 0 := by simpa [mul_sub] using hf.2.2
  have he : variationMoment p 3 - 3*variationMoment p 1 + 2*variationMoment p 0 -
      2*(∫ x, M x*(p x-1)*‖x‖^2) = ∫ x, (M x*p x-M x)*(‖x‖^2*speed x^(1:ℝ)) := by
    unfold variationMoment
    have hab := integral_sub ((hi.sub' (hj.const_mul 3)).add (hk.const_mul 2)) (hu.const_mul 2)
    simp only [Pi.add_apply] at hab
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_sub hi (hj.const_mul 3),← integral_add (hi.sub' (hj.const_mul 3)) (hk.const_mul 2),
      ← hab]
    apply integral_congr_ae
    filter_upwards with x
    rw [rpow_one,rpow_zero,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast,speed]
    ring
  rw [variationZero hf,hv,show (∫ x, (M x*p x-M x)*(‖x‖^2*speed x^(1:ℝ))) = 0 from hw] at he
  linarith
end P23081
