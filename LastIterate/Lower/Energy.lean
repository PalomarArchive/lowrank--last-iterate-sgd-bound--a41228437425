module

public import LastIterate.Lower.Path

/-!
# Energy of the smoothed deterministic path

The derivative of the scalar radius is the radius divided by time, times a factor
between 7/16 and 1/2. The moving average has bounded derivative in the sum norm.
Consequently its cumulative squared speed is at most logarithmic in the horizon.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter MeasureTheory
open scoped Topology

variable {n : ℕ} {p : Params} {x : ℝ}

noncomputable def W (n : ℕ) (x : ℝ) := weight n (log (M n / x))
noncomputable def A (p : Params) (n : ℕ) (x : ℝ) := √(p.ρ * x * W n x)

theorem weight_bounds (hn : 3 ≤ n) (u : ℝ) :
    0 < weight n u ∧ weight n u ≤ 1 := by
  have h := sub_nonneg.mpr (log_ge hn)
  unfold weight
  exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_one
    (le_add_of_nonneg_right (by positivity)) |>.trans (by norm_num)⟩

theorem W_deriv (hn : 3 ≤ n) (hM : 0 < M n) (hx : 0 < x) :
    HasDerivAt (W n) (-(1 - W n x) * W n x / (8*x)) x := by
  have hl := sub_nonneg.mpr (log_ge hn)
  have hu := (Real.hasDerivAt_log hx.ne').const_sub (log (M n))
  have hv := (((hu.neg.div_const 8).exp.const_mul (L n - 1)).const_add 1)
  have h0 : 0 < 1 + (L n-1)*exp (-(log (M n)-log x)/8) := by positivity
  have he := (hasDerivAt_const x (1:ℝ)).div hv h0.ne'
  have he' : W n =ᶠ[𝓝 x] fun a ↦ 1 / (1 + (L n-1)*exp (-(log (M n)-log a)/8)) := by
    filter_upwards [lt_mem_nhds hx] with a ha
    rw [W, weight, Real.log_div (by positivity) ha.ne']
  have hw := he.congr_of_eventuallyEq he'
  rw [he'.eq_of_nhds]
  convert hw using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem A_deriv (hn : 3 ≤ n) (hM : 0 < M n) (hp : Bounded p) (hx : 0 < x) :
    HasDerivAt (A p n) ((7 + W n x)/16 * (A p n x / x)) x := by
  rcases hp.rho.1.eq_or_lt with h | h
  · unfold A
    simp [← h]
    exact hasDerivAt_const _ _
  have hw : 0 < W n x := (weight_bounds hn _).1
  have he := ((hasDerivAt_id' x).const_mul p.ρ).mul (W_deriv hn hM hx)
  have hd := he.sqrt (by change p.ρ * x * W n x ≠ 0; positivity)
  convert hd using 1
  · rfl
  change (7 + W n x)/16 * (A p n x / x) =
    (p.ρ * 1 * W n x + p.ρ * x * (-(1 - W n x) * W n x / (8*x))) / (2 * A p n x)
  have ha : 0 < A p n x := by unfold A; positivity
  have hs : (A p n x)^2 = p.ρ * x * W n x := Real.sq_sqrt (by positivity)
  field_simp
  rw [hs]
  ring

theorem late_speed (hn : 3 ≤ n) (hM : 0 < M n) (hp : Bounded p) (hx : 1 < x) :
    (∑ j, |deriv (fun a ↦ latePath p n a j) x|) ≤ 15 * (A p n x / x) := by
  have hx' := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hw : 0 < W n x ∧ W n x ≤ 1 := weight_bounds hn _
  have ha : 0 ≤ A p n x := Real.sqrt_nonneg _
  have hd : 0 ≤ A p n x / x := div_nonneg ha hx'.le
  have he (j : Fin (dim n)) :
      |deriv (fun a ↦ latePath p n a j) x| ≤ A p n x / x *
        (|smoothPath n (log x) j| + (|path n (log x+1) j| + |path n (log x) j|)) := by
    have hu := (A_deriv hn hM hp hx').mul
      ((smooth_deriv n j hl).comp x (Real.hasDerivAt_log hx'.ne'))
    have he' : deriv (fun a ↦ latePath p n a j) x = A p n x / x *
        ((7 + W n x)/16 * smoothPath n (log x) j +
          (path n (log x+1) j - path n (log x) j)) := by
      exact hu.deriv.trans (by simp only [Function.comp_apply]; ring)
    rw [he', abs_mul, abs_of_nonneg hd]
    apply mul_le_mul_of_nonneg_left _ hd
    apply (abs_add_le _ _).trans
    apply add_le_add _ (abs_sub _ _)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (7+W n x)/16 by linarith [hw.1])]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hw.2])
  apply (sum_le_sum (fun j _ ↦ he j)).trans
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, mul_comm 15]
  apply mul_le_mul_of_nonneg_left _ hd
  linarith only [smooth_l1 n hl.le, path_l1 n hl.le, path_l1 n (by positivity : 0 ≤ log x+1)]

theorem late_energy (hn : 3 ≤ n) (hM : 0 < M n) (hp : Bounded p) (hx : 1 < x) :
    (∑ j, (deriv (fun a ↦ latePath p n a j) x)^2) ≤ 225 * (1 / x) := by
  have hx' := zero_lt_one.trans hx
  have hw : 0 < W n x ∧ W n x ≤ 1 := weight_bounds hn _
  have hr := hp.rho
  have he := sum_sq_le_sq_sum_of_nonneg (s := univ)
    (fun j _ ↦ abs_nonneg (deriv (fun a ↦ latePath p n a j) x))
  simp only [sq_abs] at he
  apply he.trans
  apply (pow_le_pow_left₀ (by positivity) (late_speed hn hM hp hx) 2).trans
  rw [mul_pow, div_pow, A, Real.sq_sqrt (mul_nonneg (mul_nonneg hr.1 hx'.le) hw.1.le)]
  have hh := (mul_le_of_le_one_right (mul_nonneg hr.1 hx'.le) hw.2).trans
    (mul_le_of_le_one_left hx'.le hr.2)
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (sq_nonneg x))
    (sq_nonneg (15:ℝ))).trans
  field_simp
  norm_num

theorem energy_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ∀ x ∈ Set.Icc a b, f x ≤ 225 * (1 / x)) :
    (∫ x in a..b, f x) ≤ 225 * log b := by
  have ha' := zero_lt_one.trans ha
  by_cases h : IntervalIntegrable f volume a b
  · have hi : ContinuousOn (fun x : ℝ ↦ 225 * (1 / x)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.mul
        (continuousOn_const.div continuousOn_id (fun x hx ↦ (ha'.trans_le hx.1).ne'))
    apply (intervalIntegral.integral_mono_on hab h hi.intervalIntegrable hf).trans
    rw [intervalIntegral.integral_const_mul,
      integral_one_div_of_pos ha' (ha'.trans_le hab),
      Real.log_div (ha'.trans_le hab).ne' ha'.ne']
    linarith only [Real.log_pos ha]
  · rw [intervalIntegral.integral_undef h]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (ha.le.trans hab))

theorem clockHeight_bound (hn : 3 ≤ n) (hp : Bounded p) {t : ℕ} (ht : t ≤ n)
    (hpad : 1 < pad n) : -(225 * L n) ≤ clockHeight p n t := by
  have hl : 1 < r n t := by
    have hpad' : 1 < (pad n:ℝ) := by exact_mod_cast hpad
    have hh : (t:ℝ) ≤ n := by exact_mod_cast ht
    unfold r N
    push_cast
    linarith
  rw [clockHeight, neg_le_neg_iff]
  rcases le_total (M n:ℝ) (r n t) with h | h
  · rw [min_eq_right h, intervalIntegral.integral_same]
    linarith only [log_ge hn]
  rw [min_eq_left h]
  have hM : 0 < M n := by exact_mod_cast (zero_lt_one.trans hl).trans_le h
  apply (energy_integral hl h _ (fun _ hx ↦ late_energy hn hM hp (hl.trans_le hx.1))).trans
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (by exact_mod_cast M_le n)) (by norm_num)

end LastIterate.Lower.Construction
