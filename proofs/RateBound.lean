import RatePair
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s k : ℕ} {d t r : ℝ} {x : GasTuple s} {X : ℝ → GasTuple s} {L : Set (GasTuple s)}
    {w n : R3} {i : Fin s} {j : Fin (k+1)} {b : Bool}

variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

noncomputable def rateFactor (d : ℝ) (k : ℕ) := d^2 / poissonProb (d^2)⁻¹ k

theorem CloudWindow.sliceFinite (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (k : ℕ) (t : ℝ) (x : GasTuple s) : sliceMass (incomingWeight f d t) k x ≠ ⊤ := by
  have hb : factorialSeries d (incomingWeight f d t) x ≤
      factorialSeries d (freeEnvelope d t (3/2)) x :=
    ENNReal.tsum_le_tsum fun n => mul_le_mul_left'
      (lintegral_mono fun y => hw.incomingEnvelope hd t (packSector (n+s) (tupleJoin (x,y)))) _
  rw [envelopeSum (by norm_num : (0:ℝ) < 3/2)] at hb
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  unfold factorialSeries at hf
  have hn := ne_top_of_le_ne_top hf (ENNReal.le_tsum k)
  have hp := poissonProbPos (a := (d^2)⁻¹) (by positivity) k
  exact fun he => hn (ENNReal.mul_eq_top.mpr (.inl ⟨(ENNReal.toReal_pos_iff.mp hp).1.ne',he⟩))

theorem CloudWindow.ratePoint (hw : CloudWindow h T e A B f) (hd : 0 < d)
    (k : ℕ) (t : ℝ) (x : GasTuple s) (i : Fin s) (w n : R3) :
    RatePair (rateFactor d k) (fun b => flightRate f d k b t x i w n)
      (d^2 * (inner ℝ ((x i).2-w) n * rawTerm f d k (s+1) t (attachParticle d x i w n)))
      |inFlux f d t x i w n| := by
  have hp := poissonProbPos (a := (d^2)⁻¹) (by positivity) k
  refine ⟨?_,flightSigned _ _ _ _ _ _ _ _,?_⟩
  · intro b
    unfold flightRate
    split
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hw.sliceFinite hd k t _)
    exact ENNReal.zero_ne_top
  have hh := (hw.fluxPair hd t x i w n).major
  have hl : |sectorFlux f d k t x i w n| ≤ |inFlux f d t x i w n| :=
    (hh.summable.le_tsum k (fun _ _ => abs_nonneg _)).trans_eq hh.tsum_eq
  intro b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by unfold rateFactor; positivity))
  unfold flightRate
  split
  · rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),sectorFlux,fluxScaleTerm,
      abs_mul,abs_mul,abs_of_pos hp,abs_of_nonneg (show 0 ≤ rawTerm _ _ _ _ _ _ from ENNReal.toReal_nonneg)]
    unfold rateFactor rawTerm
    apply le_of_eq
    rw [div_eq_mul_inv]
    calc
      _ = d^2 * |inner ℝ ((x i).2-w) n| * (sliceMass (incomingWeight f d t) k (attachParticle d x i w n)).toReal * ((poissonProb (d^2)⁻¹ k)⁻¹ * poissonProb (d^2)⁻¹ k) := by rw [inv_mul_cancel₀ hp.ne',mul_one]
      _ = _ := by ring
  rw [ENNReal.toReal_zero]
  unfold rateFactor
  positivity
end P23081
