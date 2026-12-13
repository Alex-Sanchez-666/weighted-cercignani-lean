# 6. powcor · main.tex L334–336

已反向换元，从 x=1+r 回到原半径 r。q 为任意非零实数，未限于整数。

## 论文原文

```tex
\begin{corollary}\label{powcor}
For $w_q(r)=(1+r)^q$ and every real $q\neq 0$, condition~\eqref{rational} fails on every annulus $0<a<b<\infty$.
\end{corollary}
```

## 源码

- [paperPower](../../review/ReviewVariation.lean#L27)

## Lean 输出

```lean
P23081.paperPower {a b : ℝ} (ha : 0 < a) (hab : a < b) {q : ℝ} (hq : q ≠ 0) : ¬RationalOn (powerW q) a b
def P23081.powerW : ℝ → ℝ → ℝ :=
fun q r => (1 + r) ^ q
```
