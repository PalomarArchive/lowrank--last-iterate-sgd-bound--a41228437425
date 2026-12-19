module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Improved last-iterate loss bounds for SGD with and without replacement

This statement file imports only Mathlib. It specifies the actual finite uniform sampling
laws, ordinary SGD recursion, smooth convex assumptions, and population minimizer.

The noisy result applies throughout `0 < ηβ < 2`, with a universal constant `280000`.
Its zero-noise specialization at `η = 1/β` has order `(log T)^3 / (T log log T)`.
The result gives a common guarantee for WR and one-pass WOR; it does not assert that either
sampling rule dominates the other on every problem. The upper bounds are from
"Improved last-iterate bounds for SGD with and without replacement" by Yimin Zhong and
Jiaxin Zhou, Theorem 2.1 and the loss part of Corollary 2.2. The proof reorganizes the history
comparison in a finite Hilbert space and uses conservative explicit constants.

The matching lower bounds and the impossibility of any fixed exponent saving
are proved in this project. See Section 10 of lower-bound/wr_last_iterate_sharp.tex.
Only the four advertised theorem proofs are deliberately omitted in this Challenge.
All definitions have their concrete mathematical bodies. The separately compiled Solution
provides all four proofs, using the substantive development included in this repository.
-/

@[expose] public section

namespace SGDLastIterate

/-- The real Euclidean state space in arbitrary finite dimension. -/
abbrev State (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Uniform expectation on a finite sample space, implemented as the sum divided by cardinality. -/
noncomputable def mean {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / Fintype.card Ω

/-- The finite population objective, with each of the `n` labels given equal weight. -/
noncomputable def population {d n : ℕ} (f : Fin n → State d → ℝ) (x : State d) : ℝ :=
  mean (fun z ↦ f z x)

/-- SGD starts at `x0` and applies one update for each label, in list order. -/
noncomputable def run {d n : ℕ} (g : Fin n → State d → State d)
    (η : ℝ) (x0 : State d) (labels : List (Fin n)) : State d :=
  labels.foldl (fun x z ↦ x - η • g z x) x0

/-- Expected excess population loss after `T` independent uniform updates with replacement. -/
noncomputable def wrRisk {d n : ℕ} (f : Fin n → State d → ℝ)
    (g : Fin n → State d → State d) (η : ℝ) (x0 xstar : State d) (T : ℕ) : ℝ :=
  mean (fun ω : Fin T → Fin n ↦
    population f (run g η x0 (List.ofFn ω)) - population f xstar)

/-- Expected excess population loss under a uniform ordered injective sample of `T` labels.
For `T ≤ n` this is the first `T` updates of a uniform random permutation of all labels. -/
noncomputable def worRisk {d n : ℕ} (f : Fin n → State d → ℝ)
    (g : Fin n → State d → State d) (η : ℝ) (x0 xstar : State d) (T : ℕ) : ℝ :=
  mean (fun ω : Fin T ↪ Fin n ↦
    population f (run g η x0 (List.ofFn (fun i ↦ ω i))) - population f xstar)

/-- Squared gradient noise at the population minimizer. -/
noncomputable def noiseSq {d n : ℕ} (g : Fin n → State d → State d)
    (xstar : State d) : ℝ := mean (fun z ↦ ‖g z xstar‖ ^ 2)

/-- The explicit logarithmic factor, defined also at small horizons. -/
noncomputable def polylog (T : ℕ) : ℝ :=
  Real.log ((T : ℝ) + 2) ^ 3 / Real.log (Real.log ((T : ℝ) + 2) + 2)

/-- Step-size margin for the full stable range `0 < ηβ < 2`. -/
noncomputable def delta (η β : ℝ) : ℝ := min 1 (2 - η * β)

/-- For every smooth convex finite-sum problem and `0 < ηβ < 2`, the expected last-iterate
loss is at most the explicit log-log rate plus a noise term. WR permits any positive horizon;
WOR permits every horizon through the end of the first pass, including `T = n`.
No trajectory, gradient-energy, or history-comparison estimate is assumed. -/
theorem noisy_wr_wor {d n : ℕ} (f : Fin n → State d → ℝ)
    (g : Fin n → State d → State d) (β : ℝ) (x0 xstar : State d)
    (hn : 0 < n) (hβ : 0 < β)
    (hgrad : ∀ z x, HasGradientAt (f z) (g z x) x)
    (hconv : ∀ z, ConvexOn ℝ Set.univ (f z))
    (hsmooth : ∀ z x y, ‖g z x - g z y‖ ≤ β * ‖x - y‖)
    (hmin : ∀ x, population f xstar ≤ population f x)
    (η : ℝ) (hη : 0 < η) (hηβ : η * β < 2) (T : ℕ) (hT : 0 < T) :
    let B := 280000 * polylog T *
      (‖x0 - xstar‖ ^ 2 / (delta η β ^ 3 * η * T) + η * noiseSq g xstar / delta η β ^ 4)
    wrRisk f g η x0 xstar T ≤ B ∧ (T ≤ n → worRisk f g η x0 xstar T ≤ B) := by
  sorry

/-- In interpolation (`noiseSq = 0`) at `η = 1/β`, both sampling schemes have last-iterate
expected loss bounded by `280000 β ‖x0-xstar‖² polylog(T)/T`.
This is the loss conclusion; no separate population-gradient conclusion is asserted here. -/
theorem interpolation_wr_wor {d n : ℕ} (f : Fin n → State d → ℝ)
    (g : Fin n → State d → State d) (β : ℝ) (x0 xstar : State d)
    (hn : 0 < n) (hβ : 0 < β)
    (hgrad : ∀ z x, HasGradientAt (f z) (g z x) x)
    (hconv : ∀ z, ConvexOn ℝ Set.univ (f z))
    (hsmooth : ∀ z x y, ‖g z x - g z y‖ ≤ β * ‖x - y‖)
    (hmin : ∀ x, population f xstar ≤ population f x)
    (hnoise : noiseSq g xstar = 0) (T : ℕ) (hT : 0 < T) :
    let B := 280000 * β * ‖x0 - xstar‖ ^ 2 * polylog T / T
    wrRisk f g β⁻¹ x0 xstar T ≤ B ∧ (T ≤ n → worRisk f g β⁻¹ x0 xstar T ≤ B) := by
  sorry

/-- Mean squared component gradient, with a uniform label at the specified point. -/
noncomputable def gradientMean {d n : ℕ} (g : Fin n → State d → State d) (x : State d) : ℝ :=
  mean (fun i ↦ ‖g i x‖ ^ 2)

/-- One fixed family realizes both lower bounds, with a common minimum at zero.
The pair of bounds holds on every ordered sample of distinct labels and in WOR mean.
For sufficiently many labels we also require both independent-sampling means. -/
def LowerExample (n T : ℕ) (β R A B : ℝ) : Prop :=
  ∃ (d : ℕ) (f : Fin n → State d → ℝ) (g : Fin n → State d → State d) (x0 : State d),
    0 < n ∧ ‖x0‖ ^ 2 = R ^ 2 ∧
    (∀ i x, HasGradientAt (f i) (g i x) x) ∧
    (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
    (∀ i x y, ‖g i x - g i y‖ ≤ β * ‖x - y‖) ∧
    (∀ i, f i 0 = 0) ∧ (∀ i x, 0 ≤ f i x) ∧ noiseSq g 0 = 0 ∧
    (∀ w : List (Fin n), w.Nodup → w.length = T →
      A ≤ population f (run g β⁻¹ x0 w) - population f 0 ∧
      B ≤ gradientMean g (run g β⁻¹ x0 w)) ∧
    A ≤ worRisk f g β⁻¹ x0 0 T ∧
    B ≤ mean (fun w : Fin T ↪ Fin n ↦
      gradientMean g (run g β⁻¹ x0 (List.ofFn (fun i ↦ w i)))) ∧
    (T * (T - 1) ≤ n →
      A ≤ wrRisk f g β⁻¹ x0 0 T ∧
      B ≤ mean (fun w : Fin T → Fin n ↦ gradientMean g (run g β⁻¹ x0 (List.ofFn w))))

/-- At the reciprocal smoothness step both logarithmic rates are attained together.
The positive constant and the horizon threshold are independent of β, R and n. -/
theorem sharp_wr_wor :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in Filter.atTop, ∀ β R : ℝ, 0 < β → 0 < R → ∀ n : ℕ, T ≤ n →
      LowerExample n T β R (c * β * R ^ 2 * polylog T / T)
        (c * β ^ 2 * R ^ 2 * Real.log ((T : ℝ) + 2) ^ 2 / T) := by
  sorry

/-- Any fixed reduction of the log exponent fails, even with prescribed smoothness
and radius. The WR conclusion applies, for example, at n = T². -/
theorem no_power_saving {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∀ᶠ T : ℕ in Filter.atTop, ∀ β R : ℝ, 0 < β → 0 < R → ∀ n : ℕ, T ≤ n →
      ∃ A B : ℝ, C * β * R ^ 2 * Real.log ((T : ℝ) + 2) ^ (3 - δ) / T < A ∧
        LowerExample n T β R A B := by
  sorry

end SGDLastIterate
