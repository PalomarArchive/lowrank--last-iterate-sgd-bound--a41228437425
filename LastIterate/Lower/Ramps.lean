module

public import LastIterate.Lower.Rate

/-!
# Changes of the principal exponential profile

Both endpoints of a comparison can be fractional stages. The vertex gain, the
deficit within a ramp and the one-sided estimate across separate ramps are exact
inequalities for real amplitudes. The step size may vary from stage to stage.
-/

@[expose] public section

namespace LastIterate.Lower.Ramps

/-- Amplitude increment between consecutive vertices. -/
noncomputable def inc (a : ℕ → ℝ) (i : ℕ) := a (i+1) - a i

/-- Ideal height gain on one complete ramp. -/
noncomputable def gain (a d : ℝ) := 3/10 * a^2 - 1/5 * a * d - d^2/4

noncomputable def value (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => value a i + gain (a i) (inc a i)

theorem value_succ (a : ℕ → ℝ) (i : ℕ) :
    value a (i+1) = value a i + gain (a i) (inc a i) := by rw [value]

noncomputable def mix (x p q : ℝ) := (1-x) * p + x * q

/-- The correction term makes the deficit second order within a ramp. -/
noncomputable def height (a : ℕ → ℝ) (i : ℕ) (x : ℝ) :=
  mix x (value a i) (value a (i+1)) + (inc a i)^2 * x * (1-x) / 4

/-- Ideal cross coefficient of two geometric records whose widths grow by four. -/
noncomputable def vertex (a : ℕ → ℝ) (i j : ℕ) :=
  -a i * a j * ((4:ℝ)^i / (4^i + 4^j))

noncomputable def cross (a : ℕ → ℝ) (i j : ℕ) (x y : ℝ) :=
  mix x (mix y (vertex a i j) (vertex a i (j+1)))
    (mix y (vertex a (i+1) j) (vertex a (i+1) (j+1)))

noncomputable def gap (a : ℕ → ℝ) (i j : ℕ) (x y : ℝ) :=
  height a j y - height a i x - (cross a i j x y - cross a i i x x)

theorem gain_ge {a d : ℝ} (hd : 0 ≤ d) (ha : 10*d ≤ a) : a^2 / 4 ≤ gain a d := by
  unfold gain
  nlinarith [mul_nonneg hd (sub_nonneg.mpr ha), sq_nonneg (a-10*d)]

theorem gain_le {a d : ℝ} (hd : 0 ≤ d) (ha : 10*d ≤ a) : gain a d ≤ a^2 := by
  unfold gain
  nlinarith [mul_nonneg hd (show 0 ≤ a by linarith)]

variable (a : ℕ → ℝ)

theorem vertex_self (i : ℕ) : vertex a i i = -(a i)^2 / 2 := by
  unfold vertex
  field_simp
  ring

theorem vertex_next (i : ℕ) : vertex a i (i+1) = -a i * a (i+1) / 5 := by
  unfold vertex
  rw [pow_succ (4:ℝ) i]
  field_simp
  ring

theorem vertex_reverse (i : ℕ) : vertex a (i+1) i = -4 * a i * a (i+1) / 5 := by
  unfold vertex
  rw [pow_succ (4:ℝ) i]
  field_simp
  ring

theorem cross_self (i : ℕ) (x : ℝ) :
    cross a i i x x = -(mix x (a i) (a (i+1)))^2 / 2 := by
  unfold cross mix
  rw [vertex_self, vertex_next, vertex_reverse, vertex_self]
  ring

/-- Exact directed deficit for two points on a common segment, in either order. -/
theorem same_segment (i : ℕ) (x y : ℝ) :
    gap a i i x y = -(inc a i)^2 * (y-x)^2 / 4 := by
  unfold gap height cross mix
  rw [value_succ a i, vertex_self, vertex_next, vertex_reverse, vertex_self]
  unfold gain inc
  ring

theorem vertex_gap_next (i : ℕ) :
    value a (i+1) - value a i - (vertex a i (i+1) - vertex a i i) =
      -(inc a i)^2 / 4 := by
  rw [value_succ a i, vertex_next, vertex_self]
  unfold gain inc
  ring

/-- Conditions on amplitude increments, including the switch between slow and fast steps. -/
def Admissible (a : ℕ → ℝ) : Prop := ∀ i, 0 ≤ inc a i ∧ 10 * inc a i ≤ a i

variable {a}

theorem Admissible.nonneg (h : Admissible a) (i : ℕ) : 0 ≤ a i := by
  linarith [(h i).1, (h i).2]

theorem Admissible.mono (h : Admissible a) : Monotone a :=
  monotone_nat_of_le_succ (fun i ↦ sub_nonneg.mp (h i).1)

theorem Admissible.step (h : Admissible a) (i : ℕ) :
    value a i + a i ^ 2 / 4 ≤ value a (i+1) := by
  rw [value_succ a i]
  exact add_le_add_right (gain_ge (h i).1 (h i).2) _

theorem Admissible.value_mono (h : Admissible a) : Monotone (value a) :=
  monotone_nat_of_le_succ fun i ↦
    (le_add_of_nonneg_right (by positivity)).trans (h.step i)

theorem Admissible.value_nonneg (h : Admissible a) (i : ℕ) : 0 ≤ value a i := by
  simpa only [value] using h.value_mono (Nat.zero_le i)

theorem Admissible.vertex_far (h : Admissible a) {i j : ℕ} (hij : i+2 ≤ j) :
    0 ≤ value a j - value a i - (vertex a i j - vertex a i i) := by
  have ha := h.nonneg i
  have hb := h.nonneg j
  have he : vertex a i j ≤ 0 := by
    unfold vertex
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hb) (by positivity)
  have h1 := h.step i
  have h2 := h.step (i+1)
  have h3 := h.value_mono hij
  have h4 := pow_le_pow_left₀ ha (h.mono (Nat.le_succ i)) 2
  rw [vertex_self]
  linarith

theorem Admissible.vertex_bound (h : Admissible a) {i j : ℕ} (hij : i ≤ j) {D : ℝ}
    (hd : (inc a i)^2 ≤ D) :
    -D / 4 ≤ value a j - value a i - (vertex a i j - vertex a i i) := by
  have hD := (sq_nonneg _).trans hd
  rcases eq_or_lt_of_le hij with he | he
  · subst j
    linarith
  by_cases heq : j = i+1
  · rw [heq, vertex_gap_next]
    linarith
  exact le_trans (by linarith : -D / 4 ≤ 0) (h.vertex_far (by omega))

theorem mix_ge {x p q c : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hp : c ≤ p) (hq : c ≤ q) :
    c ≤ mix x p q := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_left hq hx.1]

noncomputable def vGap (a : ℕ → ℝ) (i j : ℕ) :=
  value a j - value a i - (vertex a i j - vertex a i i)

/-- The interpolation error across separate ramps is a sum of two nonnegative
variance terms on top of the bilinear average of the four vertex gaps. -/
theorem gap_eq_average (i j : ℕ) (x y : ℝ) :
    gap a i j x y =
      mix x (mix y (vGap a i j) (vGap a i (j+1)))
        (mix y (vGap a (i+1) j) (vGap a (i+1) (j+1))) +
      (inc a i)^2 * x * (1-x) / 4 + (inc a j)^2 * y * (1-y) / 4 := by
  unfold gap
  rw [cross_self]
  unfold vGap
  rw [vertex_self a i, vertex_self a (i+1)]
  unfold height cross mix inc
  ring

theorem Admissible.forward (h : Admissible a) {i j : ℕ} (hij : i < j) {x y D : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hi : (inc a i)^2 ≤ D) (hi' : (inc a (i+1))^2 ≤ D) :
    -D/4 ≤ gap a i j x y := by
  rw [gap_eq_average]
  apply le_add_of_le_of_nonneg _ (by
    have := hy.1
    have := sub_nonneg.mpr hy.2
    positivity)
  apply le_add_of_le_of_nonneg _ (by
    have := hx.1
    have := sub_nonneg.mpr hx.2
    positivity)
  exact mix_ge hx
    (mix_ge hy (h.vertex_bound hij.le hi) (h.vertex_bound (by omega) hi))
    (mix_ge hy (h.vertex_bound hij hi') (h.vertex_bound (by omega) hi'))

/-- A surplus for comparisons spanning several complete ramps. -/
theorem Admissible.surplus (h : Admissible a) {i j k : ℕ}
    (hik : i+1 ≤ k) (hkj : k+3 ≤ j) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    a k ^ 2 / 4 ≤ gap a i j x y := by
  have hv (r s : ℕ) (hr : r ≤ k) (hs : k+3 ≤ s) : a k ^ 2 / 4 ≤ vGap a r s := by
    have hv' : vertex a r s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h.nonneg _)) (h.nonneg _))
      (by positivity)
    unfold vGap
    rw [vertex_self]
    linarith only [hv', h.value_mono hr, h.value_mono hs, h.step k, h.step (k+1), h.step (k+2),
      pow_le_pow_left₀ (h.nonneg _) (h.mono hr) 2,
      pow_le_pow_left₀ (h.nonneg _) (h.mono (Nat.le_succ k)) 2,
      pow_le_pow_left₀ (h.nonneg _) (h.mono (show k ≤ k+2 by omega)) 2]
  rw [gap_eq_average]
  have hx0 := hx.1
  have hx1 := sub_nonneg.mpr hx.2
  have hy0 := hy.1
  have hy1 := sub_nonneg.mpr hy.2
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact mix_ge hx (mix_ge hy (hv _ _ (by omega) hkj) (hv _ _ (by omega) (by omega)))
    (mix_ge hy (hv _ _ hik hkj) (hv _ _ hik (by omega)))

/-- Turning vertex gains into the hypothesis of the rate theorem. -/
theorem Admissible.fast_steps (h : Admissible a) {m : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hfast : ∀ i < m, ((i : ℝ)+1) * d ≤ a (4*m + i)) (i : ℕ) (hi : i < m) :
    ((i : ℝ)+1)^2 * d^2 / 4 ≤ value a (4*m + (i+1)) - value a (4*m + i) := by
  have hl := pow_le_pow_left₀ (by positivity) (hfast i hi) 2
  rw [mul_pow] at hl
  rw [← Nat.add_assoc]
  linarith only [hl, h.step (4*m+i)]

end LastIterate.Lower.Ramps
