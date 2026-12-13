# 8. classification · sharp.tex L113–118

把 1、r² 和给定解析约束并入向量 A。represented 是在所有正半径上的线性表示。两个物理坐标对应的约束已由 Physical 施加。raw 对应未补偿泛函，补偿泛函 E 的阈值没有额外的张成条件。

## 论文原文

```tex
\begin{corollary}\label{classification}
Under the hypotheses of Theorem~\ref{threshold} with any prescribed finite family of real-analytic radial moment constraints, let $S$ denote the span on $(0,\infty)$ of $1$, $r^2$, and the prescribed constraint profiles. A uniform bound $\D_B(f)\geq \lambda\,\W_q(f)$ ($\lambda>0$) holds on the class of Theorem~\ref{threshold} if and only if
\[
 w_q\in S\qquad\text{and}\qquad q\leq\gamma+\nu .
\]
\end{corollary}
```

## 源码

- [paperClassification](../../proofs/SharpPaper.lean#L45)
- [splitRaw](../../proofs/Classification.lean#L11)

## Lean 输出

```lean
P23081.paperClassification {K : Kernel} {q ν m L : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {A : ℝ → V} (hk : PaperRegime K ν) (hm : 0 < m) (hm' : m < 1) (hl : 1 < L)
  (hA : AnalyticOnNhd ℝ A (Set.Ioi 0)) (mass : represented A fun x => 1) (kin : represented A fun r => r ^ 2) :
  (∃ c,
      0 < c ∧
        ∀ (p : R3 → ℝ),
          RatioClass m L p → Physical p → Matches (profiles A) p → c * raw q p ≤ sphereD K fun x => M x * p x) ↔
    represented A (powerW q) ∧ q ≤ K.γ + ν
P23081.splitRaw {m L : ℝ} {p : R3 → ℝ} (hp : RatioClass m L p) (q : ℝ) :
  raw q p = (∫ (x : R3), M x * (p x - 1) * speed x ^ q) + E q p
def P23081.represented : {V : Type} → [inst : NormedAddCommGroup V] → [NormedSpace ℝ V] → (ℝ → V) → (ℝ → ℝ) → Prop :=
fun {V} [NormedAddCommGroup V] [NormedSpace ℝ V] A w => ∃ m, ∀ r > 0, m (A r) = w r
def P23081.profiles : {V : Type} → [inst : NormedAddCommGroup V] → [NormedSpace ℝ V] → (ℝ → V) → Set (R3 → ℝ) :=
fun {V} [NormedAddCommGroup V] [NormedSpace ℝ V] A => {f | ∃ m, ∀ (x : R3), x ≠ 0 → f x = m (A ‖x‖)}
def P23081.Matches : Set (R3 → ℝ) → (R3 → ℝ) → Prop :=
fun A p => ∀ a ∈ A, ∫ (x : R3), M x * (p x - 1) * a x = 0
def P23081.raw : ℝ → (R3 → ℝ) → ℝ :=
fun q p => ∫ (x : R3), M x * speed x ^ q * (p x * Real.log (p x))
```
