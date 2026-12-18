import MomentReduction
import PolarClass
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}
open TimeMesh

variable {B : Kernel} {H₀ A η M γ ν : ℝ} {b : ℝ → ℝ}

theorem Controls.moment_relaxation
    (hc : Controls {f : Density d | expGas H₀ A η M f} B (power 0)) (h₀ : 0 < H₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b x y : ℝ} {f : ℝ → Density d} {h : ℝ → ℝ},
      EntropyTrajectory B f h a b → h a ≤ H₀ →
      (∀ t ∈ Icc a b, moment A η (f t) ≤ ENNReal.ofReal M) →
      a ≤ x → y ≤ b → x ≤ y → h y ≤ h x * exp (-c*(y-x)) := by
  obtain ⟨c,hc,hc',hh⟩ := hc
  have hp := ENNReal.toReal_pos hc.ne' hc'
  refine ⟨c.toReal,hp,?_⟩
  intro a b x y f h hf hi hm hx hy he
  apply ac_decay he (ac_restrict hf.continuous hx hy he)
  have hd := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hx hy) hf.dissipation
  filter_upwards [hf.rate.restrict hx hy,hd,ae_restrict_mem measurableSet_Ioc] with t ht hu hg
  have hb : t ∈ Icc a b := ⟨hx.trans hg.1.le,hg.2.trans hy⟩
  have hl := (hh _ ⟨hf.level h₀ hi hb,hm t hb⟩).trans hu
  rw [hf.entropy_eq _ hb,← ENNReal.ofReal_toReal hc',
    ← ENNReal.ofReal_mul hp.le,ENNReal.ofReal_le_ofReal_iff (neg_nonneg.mpr ht.2)] at hl
  exact ⟨ht.1,by linarith only [hl]⟩

theorem PolarClass.enlarged (h : PolarClass d b ν)
    (hg : -(d:ℝ) < γ) (h₀ : 0 < H₀) (ha : 0 < A) (he : 0 < η) (hu : η ≤ 2)
    (hq : 0 ≤ γ+ν-2+(1-ν/2)*η) (M : ℝ) :
    Controls {f : Density d | expGas H₀ A η M f} (product γ b) (power 0) := by
  have hd := h.indices.dim
  haveI : NeZero d := ⟨by omega⟩
  let a := min A (1/4)
  have hp : 0 < a := lt_min ha (by norm_num)
  have hv : a ≤ 1/4 := min_le_right _ _
  let m := moment a η (maxwell (d:=d))
  have hm : m ≠ ⊤ := moment_gauss_small hp hv he hu
  let L := max M (m.toReal+1)
  have hL : m < ENNReal.ofReal L := by
    have hh : m.toReal < L := lt_of_lt_of_le (by linarith : m.toReal < m.toReal+1)
      (le_max_right _ _)
    exact (ENNReal.ofReal_toReal hm).symm.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hh)).mpr hh)
  have ht := (h.expo_power hg h₀ hp he hu (fun _ => by linarith) hL 0).mpr hq
  rw [show power 0 = bracket 0 by ext x; simp [power,bracket]]
  obtain ⟨c,hc,hc',hh⟩ := ht
  refine ⟨c,hc,hc',fun f hf => hh _ ⟨hf.1,?_⟩⟩
  exact (moment_decrease hf.1.pos η (min_le_left A (1/4))).trans
    (hf.2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
end P23081.V3

