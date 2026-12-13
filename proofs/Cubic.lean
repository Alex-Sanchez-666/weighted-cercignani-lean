import LogSlope
namespace P23081

theorem cubicCore {Z Y T δ R : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1/2)
    (ht : 0 < T) (hu : T ≤ 4) (hc : |T-1| ≤ 4*(5/2*δ))
    (hy : |Y| ≤ R) (hz : |Z-Y| ≤ δ*R) :
    |Z^2*T-Y^2| ≤ 20*δ*R^2 := by
  have hr := (abs_nonneg Y).trans hy
  have hp : |Z+Y| ≤ 5/2*R := by
    rw [show Z+Y = Z-Y+(Y+Y) by ring]
    apply (abs_add_le _ _).trans
    nlinarith [abs_add_le Y Y,mul_le_mul_of_nonneg_right hs hr]
  rw [show Z^2*T-Y^2 = (Z-Y)*(Z+Y)*T + Y^2*(T-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos ht,abs_mul,abs_of_nonneg (sq_nonneg Y)]
  have h₁ := mul_le_mul hz hp (abs_nonneg _) (mul_nonneg hδ hr)
  have h₂ := mul_le_mul h₁ hu ht.le (by positivity)
  have h₃ := pow_le_pow_left₀ (abs_nonneg Y) hy 2
  rw [sq_abs] at h₃
  have h₄ := mul_le_mul h₃ hc (abs_nonneg _) (sq_nonneg _)
  linarith

theorem cubicPoint {a b c d e H R : ℝ}
    (ha : |a| ≤ H) (hb : |b| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H)
    (hs : |e| * H ≤ 1/2) (h₁ : |c-a| ≤ R/2) (h₂ : |d-b| ≤ R/2) :
    |diss ((1+e*a)*(1+e*b)) ((1+e*c)*(1+e*d)) - e^2*((c+d-a-b)^2/4)| ≤
      5*|e|^3*H*R^2 := by
  obtain ⟨hA,hA'⟩ := pairClose ha hb hs
  obtain ⟨hB,hB'⟩ := pairClose hc hd hs
  obtain ⟨T,ht,hu,ht',he⟩ := logFactor hA hB hA' hB'
  have hh := (abs_nonneg a).trans ha
  have hr := (abs_nonneg _).trans h₁
  have hΔ : |c+d-a-b| ≤ R := by
    rw [show c+d-a-b = (c-a)+(d-b) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hΞ : |c*d-a*b| ≤ H*R := by
    rw [show c*d-a*b = (c-a)*d+a*(d-b) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul h₁ hd (abs_nonneg _) hr,mul_le_mul ha h₂ (abs_nonneg _) hh]
  have hy : |e*(c+d-a-b)| ≤ |e| * R := by rw [abs_mul]; gcongr
  have hz : |(1+e*c)*(1+e*d)-(1+e*a)*(1+e*b)-e*(c+d-a-b)| ≤ |e| * H * (|e| * R) := by
    rw [show (1+e*c)*(1+e*d)-(1+e*a)*(1+e*b)-e*(c+d-a-b) = e^2*(c*d-a*b) by ring,
      abs_mul,abs_pow]
    exact (mul_le_mul_of_nonneg_left hΞ (sq_nonneg |e|)).trans (le_of_eq (by ring))
  have h := cubicCore (mul_nonneg (abs_nonneg e) hh) hs ht hu ht' hy hz
  rw [← he,mul_pow] at h
  rw [show ∀ X : ℝ, X-e^2*((c+d-a-b)^2/4) = (4*X-e^2*(c+d-a-b)^2)/4 by intro X; ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith
end P23081
