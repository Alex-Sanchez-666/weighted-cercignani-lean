import WeightedSlope
open MeasureTheory Real Set Filter Topology
namespace P23081
variable {h : R3 → ℝ} {T e A B d t r c C : ℝ} {f : GasField}

variable {k a b q : ℝ} {g : ℝ → ℝ}

theorem slopeFromSquare {F : ℝ → ℝ} 
    (hu : ∀ᶠ e in 𝓝[>] (0:ℝ), |F e-c*e| ≤ C*e^2) :
    Tendsto (fun e => F e/e) (𝓝[>] 0) (𝓝 c) := by
  have ht : Tendsto (fun e : ℝ => C*e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).tendsto.const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hu,self_mem_nhdsWithin] with e he hp
  have he' : 0 < e := hp
  rw [Real.dist_eq,show F e/e-c = (F e-c*e)/e by field_simp,abs_div,abs_of_pos he',div_le_iff₀ he']
  linarith [he]

theorem Family.weightedSigns (hf : Family k a b (v k) g)
    (hq : (q = k-2 ∧ c = a) ∨ (q = k ∧ c = b)) (hc : 0 < c) (K : Kernel) :
    (∀ᶠ e in 𝓝[>] (0:ℝ), 0 < entropy3 g q e ∧ entropyChange g q e < 0 ∧
      0 < entropyChange g q (-e)) ∧
    Tendsto (fun e => sphereD K (density g (-e)) / entropyChange g q (-e)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨B,hB,hu⟩ := hf.weightedSlope hq
  have ht : Tendsto (fun e : ℝ => -e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).tendsto.neg.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have ha := mul_neg_of_neg_of_pos prefactorNegative hc
  have h1 := slopeFromSquare (F := entropyChange g q) (c := (1+logPrefactor)*c) (C := B)
    (hu.filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.2)
  have h2 : Tendsto (fun e => entropyChange g q (-e)/e) (𝓝[>] (0:ℝ)) (𝓝 (-((1+logPrefactor)*c))) := by
    apply slopeFromSquare (C := B)
    filter_upwards [ht.eventually hu] with e he
    simpa only [neg_sq,mul_neg,neg_mul] using he.2
  constructor
  · filter_upwards [h1.eventually (gt_mem_nhds ha),h2.eventually (lt_mem_nhds (neg_pos.mpr ha)),
      hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with e h₁ h₂ he hp
    have he' : 0 < e := hp
    exact ⟨(mul_pos hc he').trans_le he.1,by simpa using (div_lt_iff₀ he').mp h₁,
      by simpa using (lt_div_iff₀ he').mp h₂⟩
  obtain ⟨_,hp,D,hD,hd⟩ := hf.sphereExpansion K
  have h3 : Tendsto (fun e => sphereD K (density g (-e))/e) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply slopeFromSquare (C := sphereQ K (liftG g) + D)
    filter_upwards [ht.eventually hd,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with e he he' he''
    have hpos : 0 < e := he'
    have hlt : e < 1 := he''
    have hz := he.2
    rw [neg_sq,abs_neg,abs_of_pos hpos] at hz
    have hl := mul_le_mul_of_nonneg_right hlt.le (mul_nonneg hD (sq_nonneg e))
    rw [zero_mul,sub_zero]
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2,mul_pos hp (sq_pos_of_pos hpos)]
  have h4 := h3.div h2 (neg_pos.mpr ha).ne'
  rw [zero_div] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact div_div_div_cancel_right₀ (show 0 < e from he).ne' _ _
end P23081
