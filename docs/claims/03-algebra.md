# 3. algebra · main.tex L191–202

换元 x=1+r。C、E 是两个目标权的系数，D、F 对应额外加权能量。无额外约束时令 D=F=0。四种例外依次要求 C=0、C=E、E=0、C=−3E。具体等式由权函数代入展开，forcedOne 和 forcedThree 给积分层面的关系。

## 论文原文

```tex
\begin{lemma}\label{algebra}
Put $x=1+r\in(2,3)$.
\begin{enumerate}
\item Modulo $S_{\rm phys}$, the pair $(w_{\kappa-2},w_\kappa)$ is linearly independent on $I$ for every $\kappa\in\R\setminus\{0,2\}$.
\item Modulo $S_\kappa$, the pair $(w_{\kappa-2},w_\kappa)$ is linearly independent on $I$ for every $\kappa\in\R\setminus\{0,1,2,3\}$. At the four exceptional integers, the relations $\sum_{j\in\{3,4\}} z_j w_{q_j}\in S_\kappa$ on $I$ are spanned respectively by $w_0=1\in S_0$ ($\kappa=0$), by
\begin{equation}\label{rel13}
 w_1+w_{-1}=2+r^2w_{-1}\in S_1\quad(\kappa=1),\qquad
 w_3-3w_1=-2+2r^2+r^2w_1\in S_3\quad(\kappa=3),
\end{equation}
and by $w_0=1\in S_2$ ($\kappa=2$).
\end{enumerate}
\end{lemma}
```

## 源码

- [physical](../../proofs/Algebra.lean#L24)
- [algebra](../../proofs/Algebra.lean#L5)
- [exceptional](../../proofs/Algebra.lean#L39)
- [forcedOne](../../proofs/ForcedMoments.lean#L24)
- [forcedThree](../../proofs/ForcedMoments.lean#L45)

## Lean 输出

```lean
P23081.physical {a b k A B C E : ℝ} (ha : 0 < a) (hab : a < b) (h : Relation a b k A B C 0 E 0) (h0 : k ≠ 0)
  (h2 : k ≠ 2) : C = 0 ∧ E = 0
P23081.algebra {a b k A B C D E F : ℝ} (ha : 0 < a) (hab : a < b) (h : Relation a b k A B C D E F) (h0 : k ≠ 0)
  (h1 : k ≠ 1) (h2 : k ≠ 2) (h3 : k ≠ 3) : C = 0 ∧ E = 0
P23081.exceptional {a b k A B C D E F : ℝ} (ha : 0 < a) (hab : a < b) (h : Relation a b k A B C D E F) :
  (k = 0 → C = 0) ∧ (k = 1 → C = E) ∧ (k = 2 → E = 0) ∧ (k = 3 → C = -3 * E)
P23081.forcedOne {p : R3 → ℝ} {m L : ℝ} (hp : RatioClass m L p) (hf : FixedMoments fun x => M x * p x)
  (hw : FixedWeightedEnergy (-1) fun x => M x * p x) : variationMoment p 1 + variationMoment p (-1) = 0
P23081.forcedThree {p : R3 → ℝ} {m L : ℝ} (hp : RatioClass m L p) (hf : FixedMoments fun x => M x * p x)
  (hw : FixedWeightedEnergy 1 fun x => M x * p x) : variationMoment p 3 = 3 * variationMoment p 1
def P23081.Relation : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop :=
fun a b k A B C D E F =>
  ∀ x ∈ Set.Ioo a b, A + B * (x - 1) ^ 2 + (C + D * (x - 1) ^ 2) * x ^ (k - 2) + (E + F * (x - 1) ^ 2) * x ^ k = 0
```
