import ShiftStats
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def cool (t : ℝ) (x : Vel d) := t^d * maxwell (t • x)

variable {t : ℝ}

lemma cool_pos (ht : 0 < t) (x : Vel d) : 0 < cool t x :=
  mul_pos (pow_pos ht _) (maxwell_pos _)

@[fun_prop] lemma cool_cont (t : ℝ) : Continuous (cool t (d:=d)) := by
  unfold cool; fun_prop

lemma cool_even (t : ℝ) (x : Vel d) : cool t (-x) = cool t x := by
  simp [cool,maxwell,smul_neg]

lemma cool_stats [NeZero d] (ht : 0 < t) :
    Stats (cool t (d:=d)) 1 ((d:ℝ)/t^2) := by
  have hm := Measure.integral_comp_smul_of_nonneg volume (maxwell (d:=d)) t (hR:=ht.le)
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x : Vel d => ‖x‖^2 * maxwell x) t (hR:=ht.le)
  simp only [show Module.finrank ℝ (Vel d) = d by simp,smul_eq_mul,M_mass,M_energy] at hm he
  have hi := (integrable_comp_smul_iff volume _ ht.ne').mpr (M_int (d:=d))
  have hj := (integrable_comp_smul_iff volume _ ht.ne').mpr (M_power (d:=d) 2)
  have hu : (fun x : Vel d => ‖x‖^2 * cool t x) =
      (fun x => (t^d/t^2) * (‖t • x‖^2 * maxwell (t • x))) := by
    funext x
    rw [norm_smul,Real.norm_of_nonneg ht.le,mul_pow,cool]
    field_simp
  refine ⟨(cool_cont _).measurable,fun x => (cool_pos ht x).le,hi.const_mul _,?_,?_,?_⟩
  · unfold cool; rw [integral_const_mul,hm]; field_simp
  · rw [hu]; exact hj.const_mul _
  · rw [hu,integral_const_mul,he]; field_simp

end P23081.V3

