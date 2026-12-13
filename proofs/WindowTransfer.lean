import WindowSum
open MeasureTheory Real Set Filter
namespace P23081
variable {g : R3 → ℝ} {x y : R3}
open scoped Classical NNReal ContDiff
variable {K : Kernel} {k R H D ν r t : ℝ} {w : ℝ → ℝ}

theorem localEnergyNonneg (k : ℝ) (g : R3 → ℝ) (S : Set R3) :
    0 ≤ localEnergy k g S :=
  integral_nonneg fun x => mul_nonneg (velocityDensityPos k x).le (sq_nonneg _)

theorem TailWindow.transfer (h : TailWindow K k H R D w) {C : ℝ≥0}
    (hl : LipschitzWith C g) (a : Coeff)
    (hi : Integrable (fun x => velocityDensity k x * (g-mode a) x^2)) :
    let f := g-mode a
    localEnergy k f (outerSpeed (R+1))*unitFraction ≤
      (4:ℝ)^|k| * (4*(D*(4*quadraticForm K g) +
        localEnergy k f unitSpeed * (∫ y, partnerDensity k y) +
        2*(energy k f * ∫ y in outerSpeed (H-1), partnerDensity k y))) := by
  let f := g-mode a
  have hm : Measurable f := (hl.continuous.sub (modeCont a)).measurable
  have h1 := h.upperEnergy hm hi unitSpeedMeas MeasurableSet.univ
  have h2 := h.upperEnergy hm hi MeasurableSet.univ (outerMeas (H-1))
  rw [setIntegral_univ] at h1
  have he : localEnergy k f univ = energy k f := by rw [localEnergy,setIntegral_univ]; rfl
  rw [he] at h2
  have hh := (h.lowerEnergy hm hi).trans (mul_le_mul_of_nonneg_left
    ((h.sum hm).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (h.form hl a) h1) (mul_le_mul_of_nonneg_left h2 (zero_le 2))) (zero_le 4))) (zero_le _))
  have hd := h.cost
  have hq := formNonneg K g
  have ha := localEnergyNonneg k f unitSpeed
  have hb := he ▸ localEnergyNonneg k f univ
  have hc := integral_nonneg (f := partnerDensity k) (μ := volume) (fun y => (partnerDensityPos k y).le)
  have ht := integral_nonneg (f := partnerDensity k) (μ := volume.restrict (outerSpeed (H-1))) (fun y => (partnerDensityPos k y).le)
  have hp : 0 ≤ energy k f := hb
  have htwo (x : ℝ) : 2*ENNReal.ofReal x = ENNReal.ofReal (2*x) := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  rw [htwo,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (4:ENNReal) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (by positivity)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
end P23081
