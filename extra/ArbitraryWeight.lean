import LogPrefactor
open MeasureTheory Real
namespace P23081.Alignment

/- The unnumbered identity following Corollary 8.6 (weighted.tex, lines 263–269).
   The four hypotheses are finiteness of the four displayed ordinary integrals.
   We deduce finiteness of the remaining logarithmic integral. There is no
   power-law, radial, smoothness, strict positivity or support hypothesis. -/
theorem entropyIdentity (w f : R3 → ℝ)
    (hf : Integrable (fun x => w x * f x * log (f x)))
    (hm : Integrable (fun x => w x * M x * log (M x)))
    (hmass : Integrable (fun x => w x * (f x - M x)))
    (henergy : Integrable (fun x => w x * ‖x‖^2 * (f x - M x))) :
    Integrable (fun x => w x * f x * log (f x / M x)) ∧
    (∫ x, w x * f x * log (f x)) - (∫ x, w x * M x * log (M x)) =
      (∫ x, w x * f x * log (f x / M x)) +
      logPrefactor * (∫ x, w x * (f x - M x)) -
      (∫ x, w x * ‖x‖^2 * (f x - M x)) / 2 := by
  have hp (x : R3) :
      w x * f x * log (f x / M x) =
      w x * f x * log (f x) - w x * M x * log (M x) -
      logPrefactor * (w x * (f x - M x)) +
      w x * ‖x‖^2 * (f x - M x) / 2 := by
    by_cases hx : f x = 0
    · rw [hx, logMaxwellEq]
      ring
    rw [log_div hx (Mpos x).ne', logMaxwellEq]
    ring
  have hd : Integrable (fun x => w x * f x * log (f x) - w x * M x * log (M x)) :=
    hf.sub hm
  have h₁ : Integrable (fun x => w x * f x * log (f x) - w x * M x * log (M x) -
      logPrefactor * (w x * (f x - M x))) := hd.sub (hmass.const_mul logPrefactor)
  have h₂ := henergy.div_const (2 : ℝ)
  constructor
  · exact (h₁.add h₂).congr (Filter.Eventually.of_forall fun x => (hp x).symm)
  simp_rw [hp]
  rw [integral_add h₁ h₂, integral_sub hd (hmass.const_mul logPrefactor),
    integral_sub hf hm, integral_const_mul, integral_div]
  ring

theorem fixedBoth (w f : R3 → ℝ)
    (hf : Integrable (fun x => w x * f x * log (f x)))
    (hm : Integrable (fun x => w x * M x * log (M x)))
    (hmass : Integrable (fun x => w x * (f x - M x)))
    (henergy : Integrable (fun x => w x * ‖x‖^2 * (f x - M x)))
    (h₀ : (∫ x, w x * (f x - M x)) = 0)
    (h₂ : (∫ x, w x * ‖x‖^2 * (f x - M x)) = 0) :
    (∫ x, w x * f x * log (f x)) - (∫ x, w x * M x * log (M x)) =
      ∫ x, w x * f x * log (f x / M x) := by
  rw [(entropyIdentity w f hf hm hmass henergy).2, h₀, h₂]
  ring

#print axioms entropyIdentity
#print axioms fixedBoth
end P23081.Alignment
