import LandauControls
import UniformGrazing
import ProductThresholds
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

variable {γ H₀ q : ℝ}

lemma bracket_entropy_mono (hq : q ≤ γ) (f : Density d) :
    entropy (bracket q) f ≤ entropy (bracket γ) f := by
  apply lintegral_mono
  intro v
  dsimp only
  rw [mul_assoc,mul_assoc,ENNReal.ofReal_mul ((bracket_radial q).positive _ (norm_nonneg v)).le,
    ENNReal.ofReal_mul ((bracket_radial γ).positive _ (norm_nonneg v)).le]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  rw [bracket_repr,bracket_repr]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (bracket_ge _) hq)

theorem landau_criterion (hd : 2 ≤ d) (h₀ : 0 < H₀) (hg : -(d:ℝ) < γ) (q : ℝ) :
    LandauControls d H₀ γ (bracket q) ↔ 0 ≤ γ ∧ q ≤ γ := by
  constructor
  · intro h
    have hh := landau_necessary hd hg (bracket_radial q) h₀ h
    have hr : Comparable (power (γ+2)) (power (γ+2)) := ⟨Below.self _,Below.self _⟩
    rw [power_test,(bracket_power q).back,(scale_quotient hr.scaling).test] at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  rintro ⟨ha,hq⟩
  obtain ⟨C,hC,hc⟩ := uniform hd H₀ γ zero_lt_one
  have hp : 0 < C+1 := by positivity
  have hfin : C+1 ≠ ⊤ := by finiteness
  refine ⟨(C+1)⁻¹,ENNReal.inv_pos.mpr hfin,ENNReal.inv_ne_top.mpr hp.ne',?_⟩
  intro f hf
  have hz := hc (γ:=γ) (ν:=2) (δ:=1) hf ⟨ha,le_rfl⟩ ⟨by norm_num,le_rfl⟩
    (by linarith) ⟨zero_lt_one,le_rfl⟩
  rw [add_sub_cancel_right,grazingD,if_neg (lt_irrefl _)] at hz
  rw [ENNReal.inv_mul_le_iff hp.ne' hfin]
  exact ((bracket_entropy_mono hq f).trans hz).trans
    (mul_le_mul_of_nonneg_right le_self_add (zero_le _))

theorem critical_grazing (hd : 2 ≤ d) (H₀ : ℝ) {ν₀ : ℝ} (hp : 0 < ν₀) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ {ν δ : ℝ} {f : Density d}, Gas H₀ f →
      ν ∈ Icc ν₀ 2 → δ ∈ Ioc 0 1 →
      c * entropy (power 0) f ≤ grazingD (2-ν) ν δ f := by
  obtain ⟨C,hC,hc⟩ := uniform hd H₀ 2 hp
  have hi : 0 < C+1 := by positivity
  have hh : C+1 ≠ ⊤ := by finiteness
  refine ⟨(C+1)⁻¹,ENNReal.inv_pos.mpr hh,ENNReal.inv_ne_top.mpr hi.ne',?_⟩
  intro ν δ f hf hn hδ
  have hz := hc (γ:=2-ν) hf ⟨sub_nonneg.mpr hn.2,sub_le_self _ (hp.le.trans hn.1)⟩
    hn (by linarith) hδ
  have he : bracket (2-ν+ν-2) = power 0 := by funext x; simp [bracket,power]
  rw [he] at hz
  rw [ENNReal.inv_mul_le_iff hi.ne' hh]
  exact hz.trans (mul_le_mul_of_nonneg_right le_self_add (zero_le _))

end P23081.V3

