import PrintedMoment
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
variable {b : ℝ → ℝ} {u c C ν : ℝ}

theorem angular_of_power (hd : 2 ≤ d) (hm : Measurable b) (hp : ∀ θ ∈ front, 0 ≤ b θ)
    (hn : 0 ≤ ν ∧ ν < 2) (hu : 0 < u) (ht : u ≤ 1) (hc : 0 < c) (hC : 0 < C)
    (hg : nearBound d b ν u c C) (hi : IntegrableOn (polarWeight d b) (Ioc u (π/2))) :
    PowerAngular d b ν := by
  have ha : IntegrableOn (fun θ => polarWeight d b θ * θ^2) (Ioc 0 u) := by
    apply ((low_int hn.2 hu.le).const_mul C).mono'
      ((polar_meas d hm).mul (measurable_id.pow_const 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [id_eq,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (weight_pos hp d (interval_front ht hθ)) (sq_nonneg _))]
    refine (mul_le_mul_of_nonneg_right (hg θ hθ).2 (sq_nonneg θ)).trans_eq ?_
    rw [mul_assoc,← Real.rpow_two θ,← Real.rpow_add hθ.1,show -1-ν+2=1-ν by ring]
  have hsum := ha.union (second_on hm measurableSet_Ioc (Ioc_subset_Ioc_left hu.le) hi)
  rw [Ioc_union_Ioc_eq_Ioc hu.le (ht.trans front_interval)] at hsum
  refine ⟨angular_of_set hd hm hp hsum (by simp [Real.volume_Ioc,hu] :
    0 < volume (Ioc 0 u)) (interval_front ht) ?_,hn,u,c,C,hu,ht,hc,hC,hg⟩
  intro θ hx
  exact ((mul_pos hc (Real.rpow_pos_of_pos hx.1 _)).trans_le (hg _ hx).1).ne'

end P23081.V3

