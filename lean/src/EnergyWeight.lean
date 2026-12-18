import LandauShell
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {P : ℝ → ℝ}

lemma Profile.overSquare (hp : Profile P) : Profile (quotientCost P) := by
  obtain ⟨C,hC,hc⟩ := hp.comp
  have hp' : 0 < C := by linarith
  refine ⟨hp.meas.div (measurable_id.pow_const (2:ℕ)),?_,C*4,by linarith,?_⟩
  · intro x hx
    exact div_pos (hp.pos x hx) (by have := zero_lt_one.trans_le hx; positivity)
  intro x y hx hy h₁ h₂
  have h := hp.pos y hy
  have ha := zero_lt_one.trans_le hx
  have hb := zero_lt_one.trans_le hy
  rw [quotientCost,quotientCost,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C*P y * (2*x)^2 := mul_le_mul (hc _ _ hx hy h₁ h₂)
      (pow_le_pow_left₀ hb.le h₂ _) (sq_nonneg _) (by positivity)
    _ = _ := by ring

lemma Profile.plus (hp : Profile P) : Radial (fun s => P (1+s)) := by
  obtain ⟨C,hC,hc⟩ := hp.comp
  have hpos (s) (hs : 0 ≤ s) := hp.pos (1+s) (by linarith)
  refine ⟨⟨hp.meas.comp (measurable_const.add measurable_id),
    fun x hx => hpos x (zero_le_one.trans hx),C,hC,?_⟩,hpos,?_⟩
  · intro x y hx hy h₁ h₂
    exact hc _ _ (by linarith) (by linarith) (by linarith) (by linarith)
  intro R
  obtain ⟨N,hN⟩ := hp.polynomial
  have hi := hp.pos 1 le_rfl
  refine ⟨(2*(1+R))^N*P 1,?_⟩
  intro x hx hu
  refine (hN _ 1 (by linarith) le_rfl).trans ?_
  have hh : max ((1+x)/1) (1/(1+x)) ≤ 1+R := by
    rw [div_one]
    exact max_le (by linarith) ((div_le_self zero_le_one (by linarith)).trans (by linarith))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith) _) hi.le

lemma lowerTail_le_value {R x : ℝ} (hp : ∀ s, R ≤ s → 0 ≤ P s) (hx : R ≤ x) :
    lowerTail P R ≤ P x := by
  have hl : BddBelow (P '' Ici R) := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact hp s hs
  exact csInf_le hl (mem_image_of_mem _ (mem_Ici.mpr hx))

lemma lowerTail_positive (ha : Below (power 2) P) :
    ∀ᶠ R in atTop, 0 < lowerTail (quotientCost P) R := by
  obtain ⟨C,hc,h⟩ := easy_quotient ha
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop R₀] with R hr
  refine (inv_pos.mpr hc).trans_le (le_csInf (nonempty_Ici.image _) ?_)
  rintro _ ⟨s,hs,rfl⟩
  rw [inv_le_iff_one_le_mul₀ hc,mul_comm]
  exact hR _ (hr.trans hs)

end P23081.V3

