import BeltClear
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {t L r a H₀ z x y γ K : ℝ} {f : Density d}

def levelField (γ : ℝ) (f : Density d) (A : ℝ) :=
  {v | A < f v}.indicator fun v => ENNReal.ofReal ((max 1 ‖v‖)^γ) * dens f v

def levelCost (γ : ℝ) (f : Density d) (A : ℝ) := ∫⁻ v, levelField γ f A v

lemma level_energy (ha : 0 < a) (hz : 4 * L^2 / a ≤ z)
    (hx : a*z ≤ x) (hp : 0 ≤ y) (hy : y ≤ L^2) :
    ENNReal.ofReal (a/4) * ENNReal.ofReal z ≤ ENNReal.ofReal ((√y-√x)^2) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 4*y ≤ a*z := by nlinarith [(div_le_iff₀ ha).mp hz]
  have he : 2*√y ≤ √x := by
    nlinarith [sq_sqrt hp,sq_sqrt (by linarith : 0 ≤ x),sqrt_nonneg x,sqrt_nonneg y]
  nlinarith [sq_sqrt (by linarith : 0 ≤ x),mul_nonneg (sqrt_nonneg x)
    (sub_nonneg.mpr he)]

lemma level_test (_ha : 0 < a) (ht : SmallAngle t) (hk : 4*L^2/a ≤ K) :
    4 * outputLimit d L t ^ 2 / a ≤ K / t^(2*densityDim d) := by
  have hp := ht.1
  rw [outputLimit,Nat.mul_comm 2,pow_mul,div_pow]
  calc
    _ = 4 * L^2 / a / (t^densityDim d)^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hk (by positivity)

lemma LowerBand.level {G m A : ℝ} {I : Set ℝ} {B : Kernel}
    {v w : Vel d} {σ : Dir d}
    (h : LowerBand γ m I B) (hγ : |γ| ≤ G) (hm : 0 < m) (ha : 0 < a) (hr : 0 < r)
    (hf : Gas H₀ f) (hk : 4*L^2/a ≤ A) (hp : (w,σ) ∈ clearZone f v a r I L) :
    spikeRate d G m a r * levelField γ f A v ≤
      ENNReal.ofReal (B (radius (v,w)) (angleAt (v,w) σ)) *
      deltaSq (rootPair f) ((v,w),after (v,w) σ) := by
  by_cases hv : A < f v
  swap
  · simp [levelField,hv]
  have hw : w ∈ partner f v a r := hp.1.1
  obtain ⟨hl,hl'⟩ := clear_outputs hp
  have hx := partner_lower hf.dim hr hγ hw
  have ht := zero_lt_one.trans_le (thermalFactor_one hf.dim hr)
  have hh := (mul_le_mul_of_nonneg_left hx hm.le).trans
    (h _ (hr.trans_le hw.2.2) _ hp.1.2)
  rw [spikeRate,levelField,indicator_of_mem (show v ∈ {x | A < f x} from hv),
    mul_mul_mul_comm, mul_assoc (ENNReal.ofReal m)]
  apply mul_le_mul _ _ (zero_le _) (zero_le _)
  · rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hm.le]
    exact ENNReal.ofReal_le_ofReal hh
  · have hu : a * f v ≤ f v * f w := by
      rw [mul_comm a]; exact mul_le_mul_of_nonneg_left hw.2.1 (hf.pos _)
    have hy := mul_le_mul hl hl' (hf.pos _) ((hf.pos _).trans hl)
    rw [← sq] at hy
    simpa only [deltaSq,rootPair,after,Real.sqrt_mul (hf.pos _),dens] using
      level_energy ha (hk.trans hv.le) hu (mul_nonneg (hf.pos _) (hf.pos _)) hy

end P23081.V3

