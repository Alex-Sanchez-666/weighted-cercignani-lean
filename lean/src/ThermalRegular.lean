import HeatAnnulus
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {a R t : ℝ}

lemma cool_regular (d : ℕ) (t : ℝ) : ContDiff ℝ ⊤ (cool (d:=d) t) := by
  have h : ContDiff ℝ ⊤ (fun x : Vel d => t • x) := contDiff_id.const_smul t
  have hi := ContDiff.norm_sq ℝ h
  unfold cool maxwell
  exact contDiff_const.mul (contDiff_const.mul (hi.neg.div_const _).exp)

lemma cool_moment [NeZero d] (ht : 0 < t) (n : ℕ) :
    Integrable (fun x : Vel d => ‖x‖^n * cool t x) := by
  have hi := (integrable_comp_smul_iff volume _ ht.ne').mpr (M_power (d:=d) n)
  have he : (fun x : Vel d => ‖x‖^n * cool t x) =
      (fun x => (t^d/t^n) * (‖t • x‖^n * maxwell (t • x))) := by
    ext x
    rw [norm_smul,Real.norm_of_nonneg ht.le,mul_pow,cool]
    field_simp
  rw [he]; exact hi.const_mul _

theorem HeatTest.regular [NeZero d] (h : HeatTest a R) :
    (∀ x : Vel d, 0 < heatTest a R x) ∧
    ContDiff ℝ ⊤ (heatTest (d:=d) a R) ∧
    ∀ n : ℕ, Integrable (fun x : Vel d => ‖x‖^n * heatTest a R x) := by
  refine ⟨h.pos,?_,?_⟩
  · exact ((cool_regular d (heatScale a R)).const_smul (1-a)).add
      ((cool_regular d R⁻¹).const_smul a)
  intro n
  have hi := ((cool_moment (d:=d) h.positive n).const_mul (1-a)).add
    ((cool_moment (inv_pos.mpr h.warm) n).const_mul a)
  apply hi.congr
  filter_upwards with x
  simp only [Pi.add_apply,Pi.smul_apply,heatTest,twoMix,smul_eq_mul]; ring
end P23081.V3

