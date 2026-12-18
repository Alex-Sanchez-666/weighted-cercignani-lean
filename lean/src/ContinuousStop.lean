import ContinuousSection
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {g : GasField} {T A : ℝ}

abbrev CloudDomain (T : ℝ) := Icc (0:ℝ) T × R3 × R3

def history (g : GasField) (p : CloudDomain T) (s : ℝ) :=
  gasQ (g s (back p.1.val s p.2.1 p.2.2)) (g s (back p.1.val s p.2.1 p.2.2)) p.2.2

def stopped (g : GasField) (p : CloudDomain T) := (Ioc 0 p.1.val).indicator (history g p)

lemma stopped_eq (g : GasField) (p : CloudDomain T) :
    (∫ s in Ioc 0 T, stopped g p s) = duhamel g g p.1.val p.2.1 p.2.2 := by
  rw [stopped,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc le_rfl p.1.property.2)]
  rfl

lemma stopped_cont (hc : GasControl g T A) (hT : T ≤ 1/16) (h : SliceCont g T)
    (p : CloudDomain T) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), ContinuousAt (fun y : CloudDomain T => stopped g y s) p := by
  have ht : Continuous fun y : CloudDomain T => y.1.val := continuous_subtype_val.comp continuous_fst
  have ha : ∀ᵐ s : ℝ, s ≠ p.1.val := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ha] with s hs hs'
  rcases lt_or_gt_of_ne hs' with hlt|hgt
  · have hu : Continuous fun y : CloudDomain T => history g y s := by
      have hk : Continuous fun y : CloudDomain T => (back y.1.val s y.2.1 y.2.2,y.2.2) := by
        unfold back; fun_prop
      exact (section_continuous hc ⟨hs.1.le,hs.2⟩ hT h).comp hk
    refine hu.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [(ht.tendsto p).eventually (lt_mem_nhds hlt)] with y hy
    exact indicator_of_mem (show s ∈ Ioc 0 y.1.val from ⟨hs.1,hy.le⟩) _
  refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [(ht.tendsto p).eventually (gt_mem_nhds hgt)] with y hy
  exact indicator_of_notMem (show s ∉ Ioc 0 y.1.val from fun h => hy.not_ge h.2) _

end P23081.V3

