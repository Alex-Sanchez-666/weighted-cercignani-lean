import UniformInformation
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

noncomputable def speedReading (a : R3 → ℝ) (d T : ℝ) (z : Cloud) :=
  observedSpeed (evolve d) d a z T

def noisy (f : GasField) (d T s : ℝ) : Set Cloud :=
  {z | ∃ a, (a = slowScore ∨ a = fastScore) ∧ s ≤ |speedReading a d T z - signalCurve f a T|}

theorem CloudWindow.noisyBound (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : d ∈ Ioc 0 1) (hs : 2 ≤ |log d|) (hc : PhysicalPower f T d)
    {s : ℝ} (hu : 0 < s) :
    (initialEnsemble h e d).real (noisy f d T s) ≤
      2*((9+4*ballCap)*3^2*d^diameterPower/s^2) := by
  haveI := hw.prepared hp
  haveI : IsProbabilityMeasure (initialEnsemble h e d) := cloudProb _ (hardNormalized (by positivity) d)
  let E := fun a => {z | s ≤ |speedReading a d T z - signalCurve f a T|}
  have aux : ∀ a, a = slowScore ∨ a = fastScore →
      (initialEnsemble h e d).real (E a) ≤ (9+4*ballCap)*3^2*d^diameterPower/s^2 := by
    intro a ha
    have ht := right_mem_Icc.mpr hw.time.pos.le
    obtain ⟨hi,hb⟩ := hw.observedBound hp ht hd diameterPowerRange (evolveMeas d)
      (hw.powerPair hp ht hd.1 hc hs) ha
    apply (le_div_iff₀ (by positivity : 0 < s^2)).mpr
    rw [mul_comm]
    refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall (fun z => sq_nonneg _)) hi (s^2)).trans hb)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine measureReal_mono ?_
    intro z hz
    exact (pow_le_pow_left₀ hu.le (show s ≤ |speedReading a d T z - signalCurve f a T| from hz) 2).trans_eq
      (sq_abs _)
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (aux slowScore (.inl rfl)) (aux fastScore (.inr rfl))))
  rintro z ⟨a,rfl|rfl,hz⟩
  · exact Or.inl hz
  · exact Or.inr hz
end P23081
