import ModeAll
import InvariantLimit
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def smoothG (t : ℝ) (f : Vel d → ℝ) (x : Vel d) :=
  ∫ v, f v * maxwell (x - t • v)

variable {f g : Vel d → ℝ}

lemma M_norm (x : Vel d) : ‖maxwell x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_pos (maxwell_pos x)]
  exact maxwell_one _

lemma smoothG_bound (t : ℝ) (f : Vel d → ℝ) (x v : Vel d) :
    ‖f v * maxwell (x - t • v)‖ ≤ ‖f v‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (M_norm _)

theorem smoothG_int (hf : Integrable f) (t : ℝ) (x : Vel d) :
    Integrable (fun v => f v * maxwell (x - t • v)) := by
  have hc : Continuous (fun v => maxwell (x - t • v)) := by fun_prop
  exact hf.norm.mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Eventually.of_forall (smoothG_bound t f x))

theorem smoothG_cont (hf : Integrable f) (t : ℝ) : Continuous (smoothG t f) :=
  continuous_of_dominated (fun x => (smoothG_int hf t x).aestronglyMeasurable)
   (fun x => Eventually.of_forall (smoothG_bound t f x)) hf.norm
   (Eventually.of_forall fun v => by fun_prop)

theorem smoothG_pos (hf : Integrable f) (hn : 0 ≤ f) (ha : ∫ v, f v = 1)
    (t : ℝ) (x : Vel d) : 0 < smoothG t f x := by
  have h := (integral_pos_iff_support_of_nonneg hn hf).mp (by rw [ha]; norm_num)
  unfold smoothG
  rw [integral_pos_iff_support_of_nonneg
    (fun v => mul_nonneg (hn v) (maxwell_pos _).le) (smoothG_int hf t x)]
  exact lt_of_lt_of_le h (measure_mono (fun v hv => mul_ne_zero hv (maxwell_pos _).ne'))

theorem smoothG_sub (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    smoothG t (f-g) = smoothG t f - smoothG t g := by
  ext x
  simp only [smoothG,Pi.sub_apply,sub_mul,integral_sub (smoothG_int hf t x) (smoothG_int hg t x)]

end P23081.V3

