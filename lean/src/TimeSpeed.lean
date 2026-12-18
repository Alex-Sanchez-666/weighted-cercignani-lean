import TimeBouts
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

namespace TimeMesh
variable {a b x L : ℝ} {H : ℝ → ℝ}

def pick (h : a < b) (hx : x ∈ Ioc a b) (n : ℕ) := (cover h n hx).choose

lemma pick_ok (h : a < b) (hx : x ∈ Ioc a b) (n : ℕ) :
    pick h hx n ∈ Finset.range (n+1) ∧ x ∈ span a b n (pick h hx n) :=
  (cover h n hx).choose_spec

lemma speed_limit (h : a < b) (hx : x ∈ Ioc a b) (hd : HasDerivAt H L x) :
    Tendsto (fun n => speed H a b n (pick h hx n)) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hl⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp hd).bound (by positivity : 0 < ε/2))
  filter_upwards [(shrinks a b).eventually (gt_mem_nhds hδ)] with n hn
  have ht : tick a b n < δ := hn
  let i := pick h hx n
  obtain ⟨hu,hv⟩ := (pick_ok h hx n).2
  change edge a b n i < x at hu
  change x ≤ edge a b n (i+1) at hv
  have hp := width h n
  have hs := step a b n i
  have h₁ := @hl (edge a b n i)
    (by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hu)]; linarith)
  have h₂ := @hl (edge a b n (i+1))
    (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv)]; linarith)
  simp only [smul_eq_mul,Real.norm_eq_abs] at h₁ h₂
  rw [abs_of_neg (sub_neg.mpr hu),abs_le] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hv),abs_le] at h₂
  change dist (speed H a b n i) L < ε
  rw [Real.dist_eq,speed,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ hp,
    sub_lt_iff_lt_add,div_lt_iff₀ hp]
  constructor <;> linarith only [h₁,h₂,congrArg (fun z => z*L) hs,
    congrArg (fun z => z*ε) hs,mul_pos he hp]

end TimeMesh

end P23081.V3

