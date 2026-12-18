import ShiftInteraction
open MeasureTheory Real Set Function Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace P23081.V3
variable {d : ℕ}

def OrdinaryShape (n : ℕ) (K J : ℝ) : Template d :=
  fun g u => PacketData g u n K ∧ FlatLoss g J

def MomentShape (n : ℕ) (K : ℝ) : Template d :=
  fun g u => PacketData g u n K

variable {B : Kernel} {P : ℝ → ℝ} {f g h j : Vel d → ℝ} {H : Template d}
    {u : Vel d} {C E R a x K J η : ℝ} {n : ℕ}

lemma PriceBound.ordinary (hP : Profile P) (h : PriceBound d B logCost P n)
    (hk : 1 ≤ K) (hj : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Vel d → ℝ}, Measurable f → (∀ v, 0 < f v) →
      ∀ R, Interaction B P f (OrdinaryShape n K J) C R := by
  obtain ⟨C,hC,hc⟩ := h.real hP (show 0 ≤ 24*(K+K)^2+2*J by positivity)
    (zero_lt_one.trans_le hk)
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro f hf hp R g j u v hg hh _ _ _
  exact hc hf hg.1 hh.1 (hg.1.hot_log hh.1.toPacket hp hj hg.2 hh.2)

lemma PriceBound.exponential (hP : Profile P) (h : PriceBound d B (momentCost η) P n)
    (hk : 1 ≤ K) (hj : 0 < J) (he : 0 < η) (hu : η ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Vel d → ℝ} {R}, Measurable f → LogEnvelope f R η J →
      Interaction B P f (MomentShape n K) C R := by
  obtain ⟨C,hC,hc⟩ := h.real hP (show 0 ≤ 24*(K+K)^2+260*J by positivity)
    (zero_lt_one.trans_le hk)
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro f R hf hp g j u v hg hh h₁ h₂ hw
  exact hc hf hg hh ((show PacketData g u n K from hg).moment_pay
    (show PacketData j v n K from hh).toPacket hp he hu h₁ h₂ hw)

lemma PriceBound.background (hP : Profile P) (h : PriceBound d B logCost P n)
    (hk : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g j : Vel d → ℝ}, Measurable f → (∀ v, 0 < f v) →
      PacketData g 0 n K → PacketData j 0 n K → PairBudget B f g j C := by
  obtain ⟨C,hC,hc⟩ := h.real hP (show 0 ≤ 24*(K+K)^2 by positivity)
    (zero_lt_one.trans_le hk)
  refine ⟨C*P 1,mul_pos (zero_lt_one.trans_le hC) (hP.pos 1 le_rfl),?_⟩
  intro f g j hf hp hg hh
  simpa using hc hf hg hh (hg.cold_log hh.toPacket hp)

lemma background_budget [NeZero d] (hB : Measurable (uncurry B)) (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) (ha : 0 ≤ a) (hu : a ≤ 1)
    (h₁ : PairBudget B f g g 0) (h₂ : PairBudget B f g h C)
    (h₃ : PairBudget B f h g C) (h₄ : PairBudget B f h h C) :
    PairBudget B f (g + a • h) (g + a • h) (3*C*a) := by
  exact (PairBudget.square hB hf hg hh ha h₁ h₂ h₃ h₄).mono
    (by nlinarith [mul_le_mul_of_nonneg_right (show a^2 ≤ a by nlinarith) h₂.1])

end P23081.V3

