import TraceIterate
open MeasureTheory Real Set Filter
open scoped Classical
namespace P23081
variable {s : ℕ} {d t M : ℝ} {p q : TreeField}
variable {x : GasTuple s} {Y : ℝ → GasTuple s} {L : Set (GasTuple s)} {i : Fin s} {w : R3}
variable {h : R3 → ℝ} {T e A B : ℝ} {f : GasField}

theorem CloudWindow.tracePhysical (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : t ∈ Icc 0 treeWindow) (s : ℕ) :
    ∀ᵐ x : GasTuple s, ∀ n : ℕ,
      |physicalSeries f d t x - traceIterate d (incomingSeries f d) n s t x| ≤
        (1/2:ℝ)^n * treeCap treeRadius treeSlope t (treeEnergy x) s := by
  filter_upwards [deepDomainAE hd ht.1 s,incomingSeriesAE hd ht.1 f s] with x hx he
  intro n
  rw [← he]
  exact (hw.traceRemainder hp hd n).bound s t ht x hx

noncomputable def traceDepth (d : ℝ) (s : ℕ) :=
  ⌈((s:ℝ) * log treeRadius + |log d|) / log 2⌉₊

theorem traceDepthBound (hd : 0 < d) (s : ℕ) {n : ℕ} (hn : traceDepth d s ≤ n) :
    (1/2:ℝ)^n * treeRadius^s ≤ d := by
  have hr := zero_lt_one.trans_le treeRadiusOne
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have ha := (div_le_iff₀ h2).mp ((Nat.le_ceil (((s:ℝ)*log treeRadius + |log d|)/log 2)).trans
    (show (traceDepth d s:ℝ) ≤ (n:ℝ) by exact_mod_cast hn))
  apply (log_le_log_iff (by positivity) hd).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,one_div,log_inv]
  linarith [neg_le_abs (log d)]

theorem traceDepthLog (hs : (s:ℝ) ≤ |log d|) :
    (traceDepth d s:ℝ) ≤ (log treeRadius + 1) / log 2 * |log d| + 1 := by
  have hr := log_nonneg treeRadiusOne
  have h2 : 0 < log 2 := log_pos (by norm_num)
  unfold traceDepth
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add_right ?_ _)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith) h2.le
  
theorem CloudWindow.traceDiameter (hw : CloudWindow h T e A B f) (hp : GasProfile h)
    (hd : 0 < d) (ht : t ∈ Icc 0 treeWindow) (s : ℕ) :
    ∀ᵐ x : GasTuple s, ∀ n ≥ traceDepth d s,
      |physicalSeries f d t x - traceIterate d (incomingSeries f d) n s t x| ≤ d := by
  filter_upwards [hw.tracePhysical hp hd ht s] with x hx
  intro n hn
  exact (hx n).trans ((mul_le_mul_of_nonneg_left (capCeiling ht.2 x) (by positivity)).trans
    (traceDepthBound hd s hn))
end P23081
