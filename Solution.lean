module

public import LastIterate
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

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
  let p : LastIterate.SGDProblem d n :=
    ⟨f, g, β, x0, xstar, hn, hβ, hgrad, hconv, hsmooth, hmin⟩
  exact ⟨p.wr_noisy_bound η hη hηβ hT,
    fun hTn ↦ p.wor_noisy_bound η hη hηβ hT hTn⟩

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
  let p : LastIterate.SGDProblem d n :=
    ⟨f, g, β, x0, xstar, hn, hβ, hgrad, hconv, hsmooth, hmin⟩
  exact p.interpolation_bound hnoise hT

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
  obtain ⟨c, hc, h⟩ := LastIterate.Lower.simultaneous
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with T hT
  intro β R hb hr n hn
  obtain ⟨d, p, ⟨hβ, hnoise, hx, hz, hzero⟩, hw, hu, hg, hi⟩ := hT β R hb hr n hn
  subst β
  have hstat := p.noiseSq_zero_iff.mp hnoise
  rw [hz] at hstat
  have hpos (i : Fin n) (x : State d) : 0 ≤ p.loss i x := by
    have h0 := LastIterate.convex_first_order (p.hasGradient i) (p.convex i) 0 x
    simpa only [hzero, hstat, inner_zero_left, add_zero] using h0
  refine ⟨d, p.loss, p.grad, p.x0, p.population_nonempty, ?_, p.hasGradient,
    p.convex, p.smooth, hzero, hpos, ?_⟩
  · simpa only [LastIterate.SGDProblem.radiusSq, hz, sub_zero] using hx
  rw [← hz]
  exact ⟨hnoise, hw, hu, hg, hi⟩

/-- Any fixed reduction of the log exponent fails, even with prescribed smoothness
and radius. The WR conclusion applies, for example, at n = T². -/
theorem no_power_saving {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∀ᶠ T : ℕ in Filter.atTop, ∀ β R : ℝ, 0 < β → 0 < R → ∀ n : ℕ, T ≤ n →
      ∃ A B : ℝ, C * β * R ^ 2 * Real.log ((T : ℝ) + 2) ^ (3 - δ) / T < A ∧
        LowerExample n T β R A B := by
  obtain ⟨c, hc, he⟩ := sharp_wr_wor
  filter_upwards [he, LastIterate.Lower.power_separation hδ hC hc,
    Filter.eventually_gt_atTop (0 : ℕ)] with T hT hs ht
  intro β R hb hr n hn
  refine ⟨_, _, ?_, hT β R hb hr n hn⟩
  apply div_lt_div_of_pos_right _ (by positivity : (0 : ℝ) < T)
  change C * β * R ^ 2 * LastIterate.ell T ^ (3 - δ) < c * β * R ^ 2 * LastIterate.polylog T
  linarith only [mul_lt_mul_of_pos_right hs (by positivity : 0 < β * R ^ 2)]

end SGDLastIterate
