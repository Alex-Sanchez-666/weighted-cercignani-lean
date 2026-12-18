import OrbitSum
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {N : ℝ → ℕ} {w : ℝ → ℝ≥0∞} {Z : Dir d → ℝ}

theorem orbit_bound (hw : Measurable w) (hN : Measurable N) (hZ : Measurable Z) :
    (∫⁻ p, w (arc p) * inc Z (finalPair N p) ∂surfPair d) ≤
      ∫⁻ p, ((N (arc p) : ℝ≥0∞)^2 * w (arc p)) * inc Z p ∂surfPair d := by
  unfold finalPair
  rw [arc_split hw hN (F:=fun n p => inc Z (ends n p))
    (fun n => (inc_meas hZ).comp (ends_cont n).measurable)]
  have hr : (∫⁻ p, ((N (arc p) : ℝ≥0∞)^2 * w (arc p)) * inc Z p ∂surfPair d) =
      ∑' n, ∫⁻ p, sliceW w N n (arc p) * ((n:ℝ≥0∞)^2 * inc Z p) ∂surfPair d := by
    rw [← arc_split hw hN (F:=fun n p => (n:ℝ≥0∞)^2 * inc Z p)
      (fun n => measurable_const.mul (inc_meas hZ))]
    apply lintegral_congr; intro p; dsimp; ac_rfl
  rw [hr]
  apply ENNReal.tsum_le_tsum; intro n
  refine (inc_orbit (sliceW_meas hw hN n) hZ n).trans_eq ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr; intro p; dsimp; ac_rfl

@[fun_prop] lemma steps_meas (L r : ℝ) : Measurable (steps L r) := by
  have h : Monotone (fun x : ℝ => ⌈x⌉₊) := fun _ _ h => Nat.ceil_mono h
  exact h.measurable.comp (measurable_const.div (measurable_const.mul measurable_id))

def front := Ioc (0:ℝ) (π/2)
lemma front_meas : MeasurableSet front := measurableSet_Ioc
def foldB (b : ℝ → ℝ) (θ : ℝ) := front.indicator (fun x => ENNReal.ofReal (b x)) θ
def draw (b : ℝ → ℝ) (r θ : ℝ) := cost r θ * foldB b θ

variable {b : ℝ → ℝ} {L r : ℝ}

@[fun_prop] lemma foldB_meas (hb : Measurable b) : Measurable (foldB b) :=
  hb.ennreal_ofReal.indicator front_meas

@[fun_prop] lemma draw_meas (hb : Measurable b) (r : ℝ) : Measurable (draw b r) :=
  (cost_meas r).mul (foldB_meas hb)

theorem arc_pushed {p : Pair d} (hL : 1 ≤ L) (hr : 4*L ≤ r) (hp : arc p ∈ front) :
    arc (finalPair (steps L r) p) = pushed L r (arc p) := by
  have hu := (steps_geometry hL hr hp).2.1.2
  exact arc_ends (hu.trans (by linarith [Real.pi_pos]))

theorem orbit_accumulation (hb : Measurable b) (hL : 1 ≤ L) (hr : 4*L ≤ r)
    (hZ : Measurable Z) :
    (∫⁻ p, draw b r (arc p) * inc Z (finalPair (steps L r) p) ∂surfPair d) ≤
      ENNReal.ofReal (4*L^2) * ∫⁻ p, foldB b (arc p) * inc Z p ∂surfPair d := by
  refine (orbit_bound (draw_meas hb r) (steps_meas L r) hZ).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro p
  dsimp [draw]
  rw [← mul_assoc,← mul_assoc]
  by_cases hp : arc p ∈ front
  · apply mul_le_mul_of_nonneg_right _ (zero_le _)
    apply mul_le_mul_of_nonneg_right _ (zero_le _)
    have h := ENNReal.ofReal_le_ofReal (steps_geometry hL hr hp).2.2
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,mul_comm] at h
    exact h
  · simp [foldB,hp]

end P23081.V3

