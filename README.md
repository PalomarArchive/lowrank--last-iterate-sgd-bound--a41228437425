# Improved last-iterate bounds for SGD with and without replacement

Lean formalization of last-iterate population-loss bounds for stochastic gradient descent
under sampling with replacement (WR) and without replacement (WOR). The proof covers both
interpolation and nonzero gradient noise at the optimum, with an explicit universal constant.

The main statements are in [Challenge.lean](Challenge.lean), and their proofs are supplied by
[Solution.lean](Solution.lean). The full proof development is in [LastIterate/](LastIterate/).

The [lower-bound development](lower-bound/README.md) proves that the logarithmic
factor is sharp at step $1/\beta$ under interpolation. The Lean theorem
[`no_power_saving`](LastIterate/Lower/Sharpness.lean) rules out a uniform improvement
to $\log^{3-\delta}(T+2)$ for any fixed $\delta\gt 0$ in either sampling law.
The two original upper-bound statements are unchanged.

## Mathematical result

Let $f_1,\ldots,f_n:\mathbb{R}^{d}\to\mathbb{R}$ be differentiable convex functions whose gradients
are $\beta$-Lipschitz, where $n\ge 1$ and $\beta\gt 0$. Suppose the population objective

```math
F(x)=\frac{1}{n}\sum_{z=1}^{n} f_z(x)
```

has a minimizer $x^{\ast}$. Starting from a deterministic $x_0$, run SGD with constant step size
$\eta\gt 0$:

```math
x_{t+1}=x_t-\eta\nabla f_{z_t}(x_t).
```

Write

```math
R^{2}=\lVert x_0-x^{\ast}\rVert^{2},
\qquad
\sigma_{\ast}^{2}=\frac{1}{n}\sum_{z=1}^{n}\lVert\nabla f_z(x^{\ast})\rVert^{2},
\qquad
\delta=\min\{1,2-\eta\beta\}.
```

For a positive integer horizon $T$, define

```math
\ell_T=\log(T+2),
\qquad
\lambda_T=\log(2+\ell_T),
\qquad
P_T=\frac{\ell_T^{3}}{\lambda_T}.
```

For every $0\lt \eta\beta\lt 2$, the formalization proves

```math
\mathbb{E}\bigl[F(x_T)-F(x^{\ast})\bigr]
\le 280000\,P_T
\left(
\frac{R^{2}}{\delta^{3}\eta T}
+\frac{\eta\sigma_{\ast}^{2}}{\delta^{4}}
\right).
```

The sampling laws and permitted horizons are:

| Sampling | Distribution of the update labels | Horizons |
| --- | --- | --- |
| WR | Independent uniform labels from the population | Every $T\ge 1$ |
| WOR | A uniform ordered sample of distinct labels, equivalently a prefix of a uniform permutation | Every $1\le T\le n$, including $T=n$ |

In the interpolation regime, $\sigma_{\ast}^{2}=0$. At the greedy step $\eta=1/\beta$, the bound becomes

```math
\mathbb{E}\bigl[F(x_T)-F(x^{\ast})\bigr]
\le 280000\,\beta R^{2}\frac{P_T}{T}
=O\!\left(\frac{\beta R^{2}\log^{3} T}{T\log\log T}\right).
```

The constant is conservative. Both sampling rules satisfy the same upper bound.
The theorem makes no comparison of their losses on individual problems.

### Matching examples at the interpolating step

The theorem [`simultaneous`](LastIterate/Lower/Simultaneous.lean) proves that for
some universal $c\gt 0$, all sufficiently large $T$, all $\beta,R\gt 0$ and every
$n\ge T$, there are fixed finite-dimensional losses with a common minimizer at
the origin, zero noise and initial radius $R$ such that

```math
F(x_T)-F(x^*)\ge c\,\frac{\beta R^2 P_T}{T},\qquad
\frac{1}{n}\sum_i\|\nabla f_i(x_T)\|^2\ge c\,\frac{\beta^2 R^2\ell_T^2}{T}.
```

Both bounds hold for every ordering of $T$ distinct labels and in WOR expectation.
For $n\ge T(T-1)$ they also hold in WR expectation on the same instance. The dimension
may depend on the horizon. See the [proof guide](lower-bound/README.md) for the
construction, both manuscripts and the scope of the formal statements.

## Formal statements and scope

The independent [Challenge](Challenge.lean) states all four results in terms of the
losses, gradients and finite uniform means.

| Declaration in `Solution.lean` | Conclusion |
| --- | --- |
| `SGDLastIterate.noisy_wr_wor` | The full noisy loss bound for WR and one-pass WOR |
| `SGDLastIterate.interpolation_wr_wor` | The interpolation loss bound at $\eta=1/\beta$ |
| `SGDLastIterate.sharp_wr_wor` | One instance attaining both loss and mean squared component-gradient lower bounds |
| `SGDLastIterate.no_power_saving` | A counterexample to every fixed reduction of the third logarithmic power |

The upper bounds assume actual gradients, convexity, Lipschitz continuity of the gradients
and a minimizer of the population objective. The lower bounds construct losses satisfying
these conditions. Expectations are literal finite
averages over all words for WR and all injective words for WOR. The iteration starts at $x_0$
and performs exactly $T$ updates.

The upper bounds derive all history comparisons, gradient estimates and restart budgets
in [Main.lean](LastIterate/Main.lean). The lower bounds realize the prescribed histories
by fixed smooth convex functions in [Simultaneous.lean](LastIterate/Lower/Simultaneous.lean).
The predicate `LowerExample` in the Challenge gives the full existential statement.

The two upper-bound submissions cover population loss. The upper bound for the mean
squared component gradient, tuned-step results and quadratic special cases from the
manuscript are outside their scope. WOR is restricted to one pass.

## Upper-bound proof structure

1. **Smooth geometry and normalization.** Convexity and a Lipschitz gradient give the strong
   interpolation inequality. Centering each loss at the population minimizer separates a
   common-minimizer loss from its affine residual.
2. **Actual sampling histories.** Finite trajectories are lifted to a Hilbert space of
   histories. Coordinate permutations give the rotation and frozen-query identities. The
   residual fields have zero off-diagonal inner products under WR and nonpositive ones under WOR.
3. **History and gradient budgets.** The proof retains the loss sum while controlling radius,
   displacement, and gradient energy. Restricting permutations to the remaining positions
   constructs restarts whose starting iterate is invariant under those permutations.
4. **The log-log saving.** Gradient lag estimates and frozen-history comparisons control suffix
   averages at geometric scales. Choosing the integer scale ratio `ceil (ell M + 2)` gives the
   log-log denominator. Averaging the bounds over all restart times gives the queried-loss bound.
5. **Population risk.** WR uses an independent final query. WOR separates used and unused labels;
   deleting a used update is represented by an explicit permutation and controlled by the
   gradient estimate. The argument includes an empty unused-label set when $T=n$.

Useful entry points are:

| File | Role |
| --- | --- |
| [Challenge.lean](Challenge.lean) | Independent statement file importing only Mathlib |
| [Solution.lean](Solution.lean) | The same definitions and statements, with completed proofs |
| [LastIterate/Targets.lean](LastIterate/Targets.lean) | Original SGD problem and finite sampling risks |
| [LastIterate/FrozenSampling.lean](LastIterate/FrozenSampling.lean) | Frozen-history comparison from the sampling law |
| [LastIterate/LogFactor.lean](LastIterate/LogFactor.lean) | Geometric scale choice and logarithmic estimates |
| [LastIterate/GlobalQuery.lean](LastIterate/GlobalQuery.lean) | Restart averaging and queried-loss/gradient bounds |
| [LastIterate/DeletionSampling.lean](LastIterate/DeletionSampling.lean) | Deletion comparison and its exact sampling identity |
| [LastIterate/FiniteRisk.lean](LastIterate/FiniteRisk.lean) | Concrete WR/WOR population-risk bounds |
| [LastIterate/Main.lean](LastIterate/Main.lean) | Original step-size normalization and final theorems |

## Building

The project pins **Lean 4.35.0-rc2** in [lean-toolchain](lean-toolchain) and Mathlib revision
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. Exact dependency revisions are recorded in
[lake-manifest.json](lake-manifest.json).

With Elan installed, run from the repository root:

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:-$HOME/.cache/lean/lake}"
lake build
```

This builds the proof library, Challenge, and Solution. Missing dependencies are fetched at
their pinned revisions and compiled as needed. The environment variable disables Mathlib's
automatic precompiled-cache download; no `lake exe cache get` command is required.

The package leaves Lake's artifact-cache settings at their defaults so that verification
can use read-only dependency builds. For local development with writable dependencies,
enable the shared cache explicitly:

```sh
export LAKE_ARTIFACT_CACHE=true
export LAKE_RESTORE_ARTIFACTS=true
lake build
```

Keeping `LAKE_CACHE_DIR` at a persistent location lets compatible local builds share
artifacts. Generated files remain under `.lake/` and the selected cache directory.

The [GitHub Actions workflow](.github/workflows/lean.yml) runs on pushes to `main`, pull
requests, and manual dispatch. It builds with the pinned toolchain, audits the proof library
and submission declarations for nonstandard axioms, and runs sandboxed Comparator with Lean
and NanoDa. CI compiles missing dependencies from source and caches `.lake/` between runs;
Mathlib's precompiled-cache download is disabled. Pushes queue behind the running build so
that it can finish and save its cache. Completed targets from failed or interrupted builds
are also saved for reuse. Shared artifact-cache writes are enabled only in the CI build step,
where dependency checkouts are writable; the package defaults remain compatible with Palomar.

## Comparator and verification

[comparator.json](comparator.json) selects all four submission theorems and enables NanoDa replay.
On a Linux host where `bubblewrap` can create the required namespaces, run:

```sh
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config=comparator.json
```

The toolchain's `bin` directory is included so Comparator can find `nanoda_bin`.
Challenge and Solution are compiled separately. The four `sorry` occurrences in
`Challenge.lean` are deliberate statement placeholders; `Solution.lean` does not import that
file. All definitions in the Challenge have concrete bodies, and there are no proof holes
in the Solution or its proof development.

For the sharpness theorems, run the following on a trusted checkout.

```sh
bash lower-bound/replay.sh
```

The local build passed on Lean 4.35.0-rc2. The axiom audit checked **2,292 project
declarations**, including **1,797 lower-bound declarations**, with only `propext`,
`Classical.choice` and `Quot.sound` permitted. [Audit.lean](lower-bound/Audit.lean)
prints the statements and checks the lower-bound namespace. The script exports the seven
sharpness results directly for replay by Lean and NanoDa. Comparator separately checks
all four public statements and their proofs.

The local Comparator run used its documented unsandboxed mode because the preparation host
denied the user namespace required by `bubblewrap`. This establishes the reported local
comparison and replay, but does not constitute Palomar's sandboxed verification or registration.
No independent human peer review is claimed. The review and automation record is in
[formalization.yaml](formalization.yaml).

### Palomar mechanical check

The [manually dispatched workflow](.github/workflows/palomar.yml) calls the
[official verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92)
in full mode on the selected commit. It uses the public standard runner profile and
publishes a mechanical report as a run artifact. This check includes the frozen
dependency build, statement comparison, Lean and con-ron replay, and an advisory
NanoDa check. To also test the publication page, select the render option.
It invokes Palomar's Challenge renderer on the same commit after the mechanical
check passes. Neither step creates a registry submission or performs editorial review.

## Provenance and license

The upper bounds are from the manuscript *Improved last-iterate bounds for SGD
with and without replacement* [arxiv:2611.14811](https://arxiv.org/pdf/2611.14811v1) by **Yimin Zhong and Jiaxin Zhou**, specifically Theorem 2.1
and the loss conclusion of Corollary 2.2.

Yimin Zhong maintains the formalization. The lower bounds were developed in this
project. OpenAI Codex contributed to the construction, manuscripts, and Lean implementation.
The workflow is disclosed in [formalization.yaml](formalization.yaml).

The repository uses the [Apache License 2.0](LICENSE). Dependencies retain their own licenses.
