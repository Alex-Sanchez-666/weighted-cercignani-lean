import PowerLogGrowth
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {ν a s u θ : ℝ} {g : ℝ → ℝ}

def nearPower (ν a θ : ℝ) := θ^(-1-ν) * (log θ⁻¹)^a
def cutInt (g : ℝ → ℝ) (u s : ℝ) := ∫ θ in s⁻¹..u, g θ

lemma nearPower_meas (ν a : ℝ) : Measurable (nearPower ν a) := by
  unfold nearPower; fun_prop

lemma nearPower_cont (ν a : ℝ) (ht : θ ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (nearPower ν a) θ := by
  have hp := ht.1
  have hl := Real.log_pos (one_lt_inv₀ hp |>.mpr ht.2)
  unfold nearPower
  exact (continuousAt_id.rpow_const (Or.inl hp.ne')).mul
    (((continuousAt_id.inv₀ hp.ne').log (inv_ne_zero hp.ne')).rpow_const (Or.inl hl.ne'))

lemma cutInterval (hu : u ∈ Ioo (0:ℝ) 1) (hs : u⁻¹ < s) :
    1 < s ∧ s⁻¹ ∈ Ioo (0:ℝ) u := by
  have hi := (one_lt_inv₀ hu.1).mpr hu.2
  have hp := zero_lt_one.trans (hi.trans hs)
  exact ⟨hi.trans hs,inv_pos.mpr hp,(inv_lt_comm₀ hp hu.1).mpr hs⟩

lemma cutInt_domain (hu : u ∈ Ioo (0:ℝ) 1) (hs : u⁻¹ < s) :
    uIcc s⁻¹ u ⊆ Ioo (0:ℝ) 1 := by
  obtain ⟨_,hp,hl⟩ := cutInterval hu hs
  rw [uIcc_of_le hl.le]
  exact fun x hx => ⟨hp.trans_le hx.1,hx.2.trans_lt hu.2⟩

lemma smooth_cut (hm : Measurable g) (hc : ∀ x ∈ Ioo (0:ℝ) 1, ContinuousAt g x)
    (hu : u ∈ Ioo (0:ℝ) 1) (hs : u⁻¹ < s) :
    HasDerivAt (cutInt g u) (g s⁻¹ / s^2) s := by
  have hi : ContinuousOn g (uIcc s⁻¹ u) :=
    fun x hx => (hc _ (cutInt_domain hu hs hx)).continuousWithinAt
  have hx : StronglyMeasurableAtFilter g (𝓝 s⁻¹) volume :=
    ⟨univ,univ_mem,hm.aestronglyMeasurable⟩
  have hl := intervalIntegral.integral_hasDerivAt_left hi.intervalIntegrable hx
    (hc _ (cutInt_domain hu hs left_mem_uIcc))
  have hp := zero_lt_one.trans (cutInterval hu hs).1
  convert hl.comp s ((hasDerivAt_id' s).inv hp.ne') using 1
  ring

end P23081.V3

