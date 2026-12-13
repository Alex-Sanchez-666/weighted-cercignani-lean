import InitialGap
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

variable {v n : R3} {r : ℝ}
variable {ρ η : ℝ} {j : Fin s}
def SpeedSeparated (η : ℝ) (x : GasTuple s) :=
  ∀ i j, i ≠ j → η ≤ ‖(x i).2 - (x j).2‖

def nearTimes (ρ t : ℝ) (x : GasTuple s) (i j : Fin s) :=
  {r : ℝ | i ≠ j ∧ ‖(freeTrack t x r i).1 - (freeTrack t x r j).1‖ ≤ ρ}

theorem nearSpan (hv : SpeedSeparated η x) (hη : 0 < η)
    {u : ℝ} (hr : r ∈ nearTimes ρ t x i j) (hu : u ∈ nearTimes ρ t x i j) :
    |r-u| ≤ 2*ρ/η := by
  have he : (r-u) • ((x i).2 - (x j).2) =
      ((freeTrack t x r i).1 - (freeTrack t x r j).1) -
      ((freeTrack t x u i).1 - (freeTrack t x u j).1) := by
    simp only [freeTrack,back]
    module
  apply (le_div_iff₀ hη).mpr
  refine (mul_le_mul_of_nonneg_left (hv i j hr.1) (abs_nonneg (r-u))).trans ?_
  rw [← Real.norm_eq_abs,← norm_smul,he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hr.2 hu.2)

theorem nearLength (hv : SpeedSeparated η x) (hη : 0 < η) (hρ : 0 ≤ ρ) (t : ℝ) (i j : Fin s) :
    volume.real (nearTimes ρ t x i j) ≤ 4*ρ/η := by
  rcases (nearTimes ρ t x i j).eq_empty_or_nonempty with he|⟨u,hu⟩
  · rw [he,measureReal_empty]; positivity
  have hh : nearTimes ρ t x i j ⊆ Icc (u-2*ρ/η) (u+2*ρ/η) := by
    intro r hr
    have ha := abs_le.mp (nearSpan hv hη hr hu)
    exact ⟨by linarith,by linarith⟩
  refine (measureReal_mono hh (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top)).trans ?_
  rw [volume_real_Icc]
  exact max_le (by apply le_of_eq; ring) (by positivity)

theorem nearUnion (hv : SpeedSeparated η x) (hη : 0 < η) (hρ : 0 ≤ ρ) (t : ℝ) :
    volume.real {r | freeTrack t x r ∉ permitted ρ s} ≤ (s:ℝ)^2 * (4*ρ/η) := by
  have he : {r | freeTrack t x r ∉ permitted ρ s} =
      ⋃ i : Fin s, ⋃ j : Fin s, nearTimes ρ t x i j := by
    ext r
    simp [permitted,allowed,nearTimes]
  rw [he]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ =>
    (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ =>
      nearLength hv hη hρ t i j)).trans_eq ?_)
  simp [sq,mul_assoc]
end P23081
