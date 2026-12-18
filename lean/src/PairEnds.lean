import RelEnds
import PairProximity
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

open Metric
variable {u v : Vel d → ℝ} {δ r s : ℝ} {M : ℝ≥0∞}

lemma pair_edge_point (u v : Vel d → ℝ) (p : Phase d) (δ r s : ℝ) :
    (discarded δ (r+s)).indicator (field2 (tensor2 u v)) p ≤
    proximity δ u v p + outer (tailFn r (field2 u)) (field2 v) p +
      outer (field2 u) (tailFn s (field2 v)) p := by
  by_cases he : p ∈ discarded δ (r+s)
  swap
  · rw [indicator_of_notMem he]; exact zero_le _
  rw [indicator_of_mem he,field2_tensor]
  rcases he with hn|hf
  · rw [near_eq,indicator_of_mem (show p ∈ {q | radius q ≤ δ} from hn.le)]
    exact le_self_add.trans le_self_add
  · have hh : r < ‖p.1‖ ∨ s < ‖p.2‖ := by
      unfold radius at hf
      by_contra! h
      linarith [norm_sub_le p.1 p.2]
    rcases hh with h|h
    · refine le_add_right (le_add_left ?_)
      exact le_of_eq (by simp [outer,tailFn,h])
    · refine le_add_left ?_
      exact le_of_eq (by simp [outer,tailFn,h])

lemma tensor_edge (hu : SqInt u) (hv : SqInt v)
    (hh : ∀ x, (∫⁻ y in closedBall x δ, field2 v y) ≤ M) (r s : ℝ) :
    edge2 δ (r+s) (tensor2 u v) ≤ sqCost u*M + tail2 r u*sqCost v + sqCost u*tail2 s v := by
  have h₁ := field2_meas hu.meas
  have h₂ := field2_meas hv.meas
  have he := lintegral_mono (μ:=volume) (fun p => pair_edge_point u v p δ r s)
  rw [lintegral_indicator (discarded_meas _ _),
    lintegral_add_right _ (outer_meas h₁ (tailFn_meas _ h₂)),
    lintegral_add_left (proximity_meas hu hv δ),
    outer_int h₁ (tailFn_meas _ h₂),outer_int (tailFn_meas _ h₁) h₂] at he
  exact he.trans (add_le_add (add_le_add (proximity_int hu hv hh) le_rfl) le_rfl)

theorem tensor_ends {U V : ℕ → Vel d → ℝ} {A B : ℝ}
    (hu : ∀ n, SqInt (U n)) (hv : ∀ n, SqInt (V n))
    (hA : ∀ n, mass2 (U n) ≤ A) (hB : ∀ n, mass2 (V n) ≤ B)
    (htu : Tight2 U) (htv : Tight2 V) (hh : Diffuse V) :
    Ends (fun n => tensor2 (U n) (V n)) := by
  intro ε he
  obtain ⟨η,hη,hη'⟩ := small_coefficient
    (by finiteness : (2*ENNReal.ofReal A+ENNReal.ofReal B) ≠ ⊤) he
  obtain ⟨δ,hδ,hd⟩ := hh _ hη
  obtain ⟨r,hr,hr'⟩ := htu _ hη
  obtain ⟨s,hs,hs'⟩ := htv _ hη
  refine ⟨min δ 1,r+s,lt_min hδ zero_lt_one,by linarith,(min_le_right _ _).trans (by linarith),?_⟩
  filter_upwards [hd,hr',hs'] with n hn hur hvs
  have h₁ := ((hu n).cost.le.trans (ENNReal.ofReal_le_ofReal (hA n)))
  have h₂ := ((hv n).cost.le.trans (ENNReal.ofReal_le_ofReal (hB n)))
  refine (edge2_mono _ (min_le_left _ _) le_rfl).trans
    ((tensor_edge (hu n) (hv n) hn r s).trans ?_)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ (zero_le _))
    (mul_le_mul hur h₂ (zero_le _) (zero_le _)))
    (mul_le_mul h₁ hvs (zero_le _) (zero_le _))).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left le_self_add (zero_le _)).trans hη')
  exact le_of_eq (by ring)

end P23081.V3

