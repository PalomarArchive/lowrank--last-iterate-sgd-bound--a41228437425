# Sharpness of the last-iterate bound

At step $1/\beta$, the worst-case last-iterate population loss has order

```math
\frac{\beta R^2}{T}\,P_T,\qquad
P_T=\frac{\log^3(T+2)}{\log(2+\log(T+2))}.
```

This matches the interpolation upper bound of [Zhong and Zhou, Corollary 2.2](https://arxiv.org/pdf/2611.14811).
The proof in [Sharpness.lean](../LastIterate/Lower/Sharpness.lean) covers independent uniform
sampling with replacement (WR) and sampling without replacement (WOR). It excludes every
fixed improvement of the exponent from $3$ to $3-\delta$, including $\delta=1$, since

```math
\frac{P_T}{\log^{3-\delta}(T+2)}
=\frac{\log^\delta(T+2)}{\log(2+\log(T+2))}\longrightarrow\infty
\qquad (\delta>0).
```

The two proof manuscripts describe the [one-pass construction](last_iterate_sharp.tex)
and the [independent-sampling construction](wr_last_iterate_sharp.tex).
Section 10 of the independent-sampling manuscript gives the simultaneous
result below. Lean uses one construction for both sampling laws.

## Quantifiers and scope

There is a universal $c\gt 0$ such that for every sufficiently large $T$, every
$\beta,R\gt 0$, and each population size $n$ in the ranges below, there is a
finite-dimensional example satisfying the stated lower bound. The losses are convex
with $\beta$-Lipschitz gradients, have a common minimizer $x_{\ast}=0$, and vanish there.
Their uniform average is $F$ and $\lVert x_0-x_{\ast}\rVert=R$. The losses are fixed before
drawing any labels. They and the dimension may depend on the horizon.

Define $\mathcal G(x)=n^{-1}\sum_i\lVert \nabla f_i(x)\rVert^2$. The two lower bounds are

```math
F(x_T)-F(x_{\ast})\ge c\frac{\beta R^2 P_T}{T},\qquad
\mathcal G(x_T)\ge c\frac{\beta^2 R^2\log^2(T+2)}{T}.
```

| Sampling | Population size | How the inequalities hold |
| --- | --- | --- |
| WOR | $n\ge T$ | For every ordered list of $T$ distinct labels, hence also in expectation |
| WR | $n\ge T(T-1)$ | In expectation over the independent uniform draws |

[Simultaneous.lean](../LastIterate/Lower/Simultaneous.lean) constructs **one instance**
for both quantities and both sampling laws whenever the WR size condition holds.
The WR condition ensures a simple probability bound. The theorem leaves open
what can be achieved for smaller populations. No sharpness claim is made for
every step size, fixed dimension, or the separate noise term.
The upper bound on $\mathcal G$ comes from the paper. The upper bound on loss
is also formalized in [Main.lean](../LastIterate/Main.lean).

### Public declarations

```lean
import LastIterate
open LastIterate LastIterate.Lower

#check sharp_interpolation  -- InterpolationClaim ∧ SharpWR ∧ SharpWOR
#check no_power_saving      -- 0 < δ → ¬ ImprovedWR δ ∧ ¬ ImprovedWOR δ
#check simultaneous
```

- [Sharpness.lean](../LastIterate/Lower/Sharpness.lean) proves `sharp_wr`, `sharp_wor`
  and their combination with the repository's upper bound. `no_power_saving` takes
  only the positivity of the proposed saving as a hypothesis.
- [Simultaneous.lean](../LastIterate/Lower/Simultaneous.lean) proves the table.
  The hypotheses fix $T,\beta,R,n$ before the problem is constructed. The
  quantifier over label orderings comes after construction.
- [FixedRadius.lean](../LastIterate/Lower/FixedRadius.lean) rescales the prescribed
  states by $R/\lVert y_\varnothing\rVert$ and the heights by its square before interpolation.
  Its `fixed_radius` theorem and [GradientSharpness.lean](../LastIterate/Lower/GradientSharpness.lean)'s
  `gradient_lower` also provide separate proofs using an independent extra query.
  Those estimates give $1/n$ in WOR and $1/T$ in WR for $n\ge T(T+1)$.

## From histories to population loss

For a word $w$ of distinct labels, write $y_w$ for its prescribed state and $w^-$
for the word with the last letter removed. At a nonempty word define
$g_w=y_{w^-}-y_w$. The interpolation test at unit smoothness is

```math
0\le\theta_w\le\langle g_w,y_w\rangle,\qquad
\theta_w+\langle g_w,y_v-y_w\rangle\le\theta_v
```

whenever $w,v$ have the same last letter. [Envelope.lean](../LastIterate/Lower/Envelope.lean)
and [Histories.lean](../LastIterate/Lower/Histories.lean) construct one function
per label from these tests by a Moreau envelope of a finite maximum of affine
functions and zero. The resulting functions are defined on the entire space.
They realize the update and the exact query loss
$\theta_w+\lVert g_w\rVert^2/2$ at $y_{w^-}$.

For **WOR**, delete each visited label once. Nonexpansiveness bounds the sum
of the squared displacements by $\lVert y_{\varnothing}\rVert^2$.
[`Compatible.transfer`](../LastIterate/Lower/Transfer.lean) then bounds
population loss from below by $\beta(T\theta_T-R^2/2)/T$ on a full pass.

For the **independent-query proof of WR**, prescribe histories through depth $T+1$. Draw an independent
label after the $T$ updates. The expected loss of this query equals the
population risk. The probability that all $T+1$ labels are distinct is at
least $1-T(T+1)/(2n)\ge 1/2$ for $n\ge T(T+1)$. All repeated histories are
evaluated with the same functions, and their losses are nonnegative.
[`Compatible.transfer_wr`](../LastIterate/Lower/Independent.lean) proves the
corresponding inequality directly for the repository's finite means.

The WR construction needs an initial squared norm of order $T$ even when the
alphabet has size $T^3$. [Kernel.lean](../LastIterate/Lower/Kernel.lean) constructs
finite-dimensional Gaussian features. At each dyadic scale a stationary
age profile controls the change in the kernel arguments. A difference in
word lengths forces either a change in the age profile or a loss of correlation.
[`Gaussian.linear_margin_exists`](../LastIterate/Lower/Margin.lean) proves
a margin of $\min(1,u)/(512L)$ with initial squared norm at most $26112N$
for every finite alphabet at all sufficiently large horizons.

The independent-sampling manuscript scales the Gaussian block by $\sqrt{2^{-8}/L}$. In Lean the
factor $\sqrt{128/L}$ lets the two sampling models use the same allowance.
Its self product is then bounded below by $-24576$. The extra scalar
$25000\sqrt N+r/\sqrt N$ with height $1+r/N$ covers this cost and has zero
directed gap. See [Buffer.lean](../LastIterate/Lower/Buffer.lean) and
[Common.lean](../LastIterate/Lower/Common.lean).

The gradient proof also uses the actual histories.
[TerminalStep.lean](../LastIterate/Lower/TerminalStep.lean) shows that an unused
label starts with a zero coordinate in the main record. At depth $h$ its rank
becomes zero and this coordinate is at least $\zeta\log(h+2)/1000$ before
rescaling. This gives a lower bound $G$ on each squared gradient at a fresh
terminal query for the rescaled unit-smooth losses. For WOR let $x^{(-i)}$
be the state after deleting the update with label $i$. Lipschitz continuity gives
$G/2\le \lVert \nabla f_i(x_T)\rVert^2+\lVert x_T-x^{(-i)}\rVert^2$ for every visited label.
Summing and using the deletion estimate gives
$\sum_i\lVert \nabla f_i(x_T)\rVert^2\ge TG/2-R^2$.
[GradientHistory.lean](../LastIterate/Lower/GradientHistory.lean) proves this
inequality. For WR the independent query again suffices.

### All sampling fractions on the same problem

[EveryOrder.lean](../LastIterate/Lower/EveryOrder.lean) combines the height
and terminal gradient on the same histories. Take the maximum word length
$h=T$ for $T\le n\le 2T$ and use the deletion bounds above, dividing the sums
by $n$. Since $T/n\ge 1/2$, the loss and gradient retain the full order.
For $n\ge 2T$ take $h=T+1$. At least half of the labels are unused at time
$T$. For each such label $i$, the word $wi$ gives a prescribed fresh query,
so $f_i(y_w)\ge\theta_{T+1}$ and $\lVert \nabla f_i(y_w)\rVert^2\ge G$ at unit
smoothness. Both arguments hold for every ordered list of distinct labels.

For WR, only the first $T$ draws now need to be distinct. The probability
is at least $1-T(T-1)/(2n)$ by a union bound over pairs of positions.
The two quantities are nonnegative for every word, including repeats.
This gives the WR conclusion of `simultaneous` with probability mass at
least one half in the stated range.

## Uniform comparison of two depths

In [Construction.lean](../LastIterate/Lower/Construction.lean) the argument `n`
is the maximum word length, denoted by $h$ here. It is $T$ for WOR and $T+1$
for WR. Let

```math
\begin{aligned}
m &= \max\{j\ge1:j^{10000j}\le h\},&
r_0&=\lfloor h^{4/5}\rfloor,&
N&=h+r_0,\\[2pt]
L&=\log N,& B&=100\log m,& M_0&=\lfloor N/m^{100m}\rfloor .
\end{aligned}
```

The source and target queries have depths $t+1$ and $s+1$ with remaining
times $a=N-t-1$ and $b=N-s-1$. Write $u=|\log b-\log a|$. It suffices
to treat distinct depths with **both** $a,b\in[r_0,M_0]$. On this interval
the manuscript's truncated logarithmic separation $v_*$ equals $u$.
The available allowance is

```math
A(a,b)=
\begin{cases}
\min(1,u)/(512L),& b<a,\\[2pt]
u/(4096L^2),& b>a .
\end{cases}
```

For a record with weights $P_i(a)$ and widths $w_i(a)$ use the ideal product

```math
C(a,b)=-\sum_{i,j}P_i(a)P_j(b)
  \frac{w_i(a)}{w_i(a)+w_j(b)} .
```

Let $H$ denote `profileHeight` and $X$ the vector of the two logarithmic
clocks and all rotation planes. The quantity `idealCost` is

```math
D(a,b)=H(a)-H(b)+
\langle X(a+1)-X(a), X(b)-X(a)\rangle
+\sum_{\text{records}}(C(a,b)-C(a,a)).
```

Here $H,X$ are indexed by remaining time. The scalar coordinate and its
height $a/N$ have already been removed. A positive manuscript gap has the
opposite sign to $D$ for the included blocks.

[Ideal.lean](../LastIterate/Lower/Ideal.lean) defines the following uniform
comparison. Fix one tuple of parameters satisfying `Allowed` and $K\ge0$,
with $0\lt\zeta_0,\zeta\le1$, $0\le\epsilon\le1/10$ and
$\gamma,\rho,\sigma,\eta,\omega\in[0,1]$. For a suitable such choice,
all sufficiently large $h$ and all the pairs above satisfy

```math
D(a,b)\le
\begin{cases}
-3m^4,& \log b-\log a\ge B,\\[2pt]
A(a,b)/4,& \text{otherwise}.
\end{cases}
```

For the late part of the construction write $M=\lfloor M_0/m^{700m}\rfloor$,
$y(a)=\max(\log(M/a),0)$ and $d=|y(b)-y(a)|$. Let $\lambda_a$ be the
amplitude multiplier `lam` in [Construction.lean](../LastIterate/Lower/Construction.lean).
The weight at the source is $p_a=p(y(a))$ for the function $p$ in step 3.

The Lean proof of this inequality is [`ideal_family`](../LastIterate/Lower/Sharpness.lean).
It follows from `wave_family` through the normalized late comparison.
Here are the main estimates, with their formal constants.

1. [Distant.lean](../LastIterate/Lower/Distant.lean) proves the first branch. The
   early clock gains an exponential in the backward logarithmic separation.
   At $B=100\log m$ this gives a factor $m^{25}$.
2. [BaseGap.lean](../LastIterate/Lower/BaseGap.lean) treats the remaining pairs.
   Let $\ell=mB(\lambda_b-\lambda_a)$ denote the change in amplitude multiplied by
   $mB$, and let $Z$ be the squared logarithmic distance capped at $B^2$ when
   the fast ramps are reached, and zero otherwise. The base gap is at least
   $a_{\ast}[\min(1,u)+\ell^2]/L-\zeta^2 Z$, with $a_{\ast}\gt 0$ independent of $\zeta$.
   [WaveGap.lean](../LastIterate/Lower/WaveGap.lean) gives the exact identity
   relating this gap and the late terms to $A/4-D$.
3. [DriftIntegral.lean](../LastIterate/Lower/DriftIntegral.lean) integrates
   $p(y)=[1+(L-1)e^{-y/8}]^{-1}$ and its cube root over the same forward
   interval. Denote the integrals by $J$ and $X$. For length at least one,
   $p(y_{\rm end})^{1/3}\le 2X$ by comparing on the last unit.
   Therefore $J\le Xp(y_{\rm end})^{2/3}\le4X^3$.
   [DriftGain.lean](../LastIterate/Lower/DriftGain.lean) obtains a gain
   of at least $\eta(J+Z)/4096$.
4. [LongClock.lean](../LastIterate/Lower/LongClock.lean) bounds the smooth clock
   from below by $-1500\rho J$ forward for $d\ge1$ and
   $\rho p_a(e^{d/8}/640-1300)$ backward, with $d$ the distance in the late
   logarithmic variable $y$. [ShortClock.lean](../LastIterate/Lower/ShortClock.lean)
   uses the integer spacing of the clock times. For an active source and $d\le1$
   the absolute gap is at most $1228800\rho p_a d^2$. The inactive endpoint
   is handled separately.
5. [DyadicMass.lean](../LastIterate/Lower/DyadicMass.lean) sums the radial losses
   over their support. [DyadicTurn.lean](../LastIterate/Lower/DyadicTurn.lean)
   bounds the switching error by telescoping the increments of $kv/(k+v)$ as
   the scale $k$ doubles. [WaveEstimate.lean](../LastIterate/Lower/WaveEstimate.lean)
   proves that the finite rotations cost at most $194001\min(1,u)/L$ beyond
   the radial estimate.
6. [WaveFamily.lean](../LastIterate/Lower/WaveFamily.lean) and
   [LateFamily.lean](../LastIterate/Lower/LateFamily.lean) choose all constants
   independently of the horizon. Lean takes $\rho=\epsilon^2$ and
   $\eta=4096(1501+264)\rho$ for the late blocks. After fixing a sufficiently
   large comparison window $U$, it sets $\omega=e^{-U}/4$ and chooses
   $\epsilon\gt 0$ small enough that the positive contribution from one active
   scale dominates the quadratic losses. Finally the common late prefactor
   $\sigma$ and fast ramp speed $\zeta$ are chosen to absorb the remaining
   costs into the base gap. In this calculation $\eta$ is a record coefficient.
   The SGD step remains $1/\beta$.

## Verified reductions

| Lean result | What it establishes |
| --- | --- |
| [`Mature.ideal_error`](../LastIterate/Lower/Ideal.lean) | The total error from the finite age records is at most $\min(1,u)/(16384L^2)\le A/4$. This includes freezing the moving source, the geometric floor, the finite tail and the denominator correction. |
| [`Mature.scalar_absorbed`](../LastIterate/Lower/ScalarCost.lean) | The scalar coordinate costs at most $A/2$ backwards in the final interval. Its forward cost is nonpositive. |
| [`Mature.tail`](../LastIterate/Lower/Interval.lean) | The long backward surplus at the cutoff also covers the initial query. |
| [`Mature.of_tail`](../LastIterate/Lower/Boundary.lean) | Monotonicity moves an early source to the cutoff. For an early target the cost is affine and the allowance concave, so the two endpoints suffice. |
| [`terminal_height`](../LastIterate/Lower/Height.lean) and [`Mature.against_zero`](../LastIterate/Lower/Mass.lean) | The terminal height grows at the desired order and the origin comparisons hold independently of the two-depth inequality. |
| [`UniformComparisons.sharp`](../LastIterate/Lower/Sharp.lean) | The same two-depth comparisons give fixed smooth losses and the two population-risk lower bounds. |

## Reproduce the checks

Run from the repository root on a trusted checkout with the pinned toolchain.

```sh
lake build
bash lower-bound/replay.sh
python3 -B lower-bound/check_wr_last_iterate_sharp.py
```

[replay.sh](replay.sh) runs [Audit.lean](Audit.lean) to print the hypotheses
and conclusions, and audit every declaration in `LastIterate.Lower`.
It then uses `leanexport` to export the seven theorems `sharp_wr`, `sharp_wor`,
`sharp_interpolation`, `no_power_saving`, `fixed_radius`, `gradient_lower`
and `simultaneous`.
NanoDa and Lean's default kernel replay the exported proofs. The permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`. The local replay
runs directly on the host. The separate [Comparator configuration](../comparator.json) checks
the two original upper bounds and the public `SGDLastIterate.sharp_wr_wor` and
`SGDLastIterate.no_power_saving` theorems against [Challenge.lean](../Challenge.lean).
The Challenge defines `LowerExample` using only Mathlib.

The [Python script](check_wr_last_iterate_sharp.py) tests 108,374 comparisons
of the Gaussian block. It uses integer arithmetic for the algebra and decimal
arithmetic for the exponential signs. The Lean argument for arbitrary horizons
is independent of this diagnostic.

The manuscripts and Lean use different choices of some auxiliary constants
and different realizations of the histories. The one-pass manuscript's
dimension estimate and asymptotic ratio are additional written claims outside
the Lean theorems.

To build both manuscripts without placing auxiliary files in the source tree,
run the following from the repository root.

```sh
mkdir -p .lake/papers
latexmk -pdf -halt-on-error -outdir=.lake/papers lower-bound/last_iterate_sharp.tex
latexmk -pdf -halt-on-error -outdir=.lake/papers lower-bound/wr_last_iterate_sharp.tex
```
