import MovingEnvelope
open MeasureTheory Real Set Filter
namespace P23081
variable {s n : ℕ} {d t L : ℝ}

theorem joinDensity (x : GasTuple s) (y : GasTuple n) (t : ℝ) :
    tupleDensity freeCloud t (tupleJoin (x,y)) =
      tupleDensity freeCloud t x * tupleDensity freeCloud t y := by
  let a := tupleOrder s n
  have he : splitPick a (tupleJoin (x,y)) = (x,y) :=
    (tupleSplit a).apply_symm_apply (x,y)
  unfold tupleDensity
  rw [← Equiv.prod_comp a (fun i => gasSection freeCloud t (tupleJoin (x,y) i)),Fintype.prod_sum_type]
  have hx : (fun i => tupleJoin (x,y) (a (.inl i))) = x := congrArg Prod.fst he
  have hy : (fun i => tupleJoin (x,y) (a (.inr i))) = y := congrArg Prod.snd he
  apply congrArg₂ (· * ·)
  · exact Finset.prod_congr rfl fun i _ => congrArg (gasSection freeCloud t) (congrFun hx i)
  · exact Finset.prod_congr rfl fun i _ => congrArg (gasSection freeCloud t) (congrFun hy i)

theorem freeProduct (x : GasTuple n) (t : ℝ) :
    exp (particleSum (freeLog t) (packSector n x)) = tupleDensity freeCloud t x := by
  change exp (∑ i, log (gasSection freeCloud t (x i))) = _
  rw [exp_sum]
  exact Finset.prod_congr rfl fun i _ => exp_log (freePositive t _ _)

theorem freeTupleIntegral (n : ℕ) (t : ℝ) :
    (∫⁻ y : GasTuple n, ENNReal.ofReal (tupleDensity freeCloud t y)) = 1 := by
  have hi : Integrable (tupleDensity freeCloud t (s := n)) :=
    Integrable.fintype_prod (f := fun _ : Fin n => gasSection freeCloud t) (fun _ => (freeMassInt t).1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun y =>
      Finset.prod_nonneg (fun i _ => (freePositive t (y i).1 (y i).2).le))),
    tupleMass (freeMassInt t).2,ENNReal.ofReal_one]

theorem envelopeSlice (hl : 0 < L) (x : GasTuple s) (n : ℕ) (d t : ℝ) :
    sliceMass (freeEnvelope d t L) n x =
      ENNReal.ofReal (L^n) * (ENNReal.ofReal (L^s * tupleDensity freeCloud t x) * (accept (d^2)⁻¹ d)⁻¹) := by
  let c := ENNReal.ofReal (L^n) * (ENNReal.ofReal (L^s * tupleDensity freeCloud t x) * (accept (d^2)⁻¹ d)⁻¹)
  have he (y : GasTuple n) : joinWeight (freeEnvelope d t L) (x,y) =
      c * ENNReal.ofReal (tupleDensity freeCloud t y) := by
    rw [joinWeight,freeEnvelope,exp_add,freeProduct,joinDensity,
      show count (packSector (n+s) (tupleJoin (x,y))) = ((n+s:ℕ):ℝ) from rfl,
      mul_comm _ (log L),← Real.rpow_def_of_pos hl,
      Real.rpow_natCast,pow_add]
    have hx : 0 ≤ tupleDensity freeCloud t x :=
      Finset.prod_nonneg fun i _ => (freePositive t (x i).1 (x i).2).le
    unfold c
    rw [mul_comm (_ * _) (L^n * L^s),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hx,ENNReal.ofReal_mul (pow_nonneg hl.le n),
      ENNReal.ofReal_mul (pow_nonneg hl.le s)]
    ring
  unfold sliceMass
  simp_rw [he]
  have hm : Measurable (tupleDensity freeCloud t (s := n)) :=
    Finset.measurable_prod _ fun i _ => (freeSectionMeas t).comp (measurable_pi_apply i)
  rw [lintegral_const_mul _ hm.ennreal_ofReal,freeTupleIntegral,mul_one]
end P23081
