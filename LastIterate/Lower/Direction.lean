module

public import LastIterate.Lower.LongClock

/-!
# Variation of the direction of the smoothed clock in logarithmic time
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n : ℕ} {p : Params} {a b x y : ℝ}

theorem smooth_lip (n : ℕ) (hx : 0 < x) (he : x ≤ y) (j : Fin (dim n)) :
    |smoothPath n y j - smoothPath n x j| ≤ 2 * (y-x) := by
  rcases he.eq_or_lt with h | h
  · simp [h]
  obtain ⟨u,hu,hd⟩ := exists_deriv_eq_slope (fun z ↦ smoothPath n z j) h
    (fun _ hv ↦ (smooth_deriv n j (hx.trans_le hv.1)).continuousAt.continuousWithinAt)
    (fun _ hv ↦ (smooth_deriv n j (hx.trans hv.1)).differentiableAt.differentiableWithinAt)
  have hu' := hx.trans hu.1
  rw [(smooth_deriv n j hu').deriv] at hd
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp hd, abs_mul, abs_of_pos (sub_pos.mpr h)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h.le)
  exact (abs_sub _ _).trans (by
    linarith only [path_bound n hu'.le j, path_bound n (by positivity : 0 ≤ u+1) j])

theorem Mature.W_lip (h : Mature p n) (ha : 0 < a) (hab : a ≤ b) :
    W n a - W n b ≤ log b - log a := by
  have hu := h.W_ratio ha hab
  have hw : 0 < W n a ∧ W n a ≤ 1 := weight_bounds h.horizon _
  have hh : exp (-((log b - log a)/8)) * W n a ≤ W n b := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    exact hu
  linarith only [hh, mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((log b-log a)/8))) hw.1.le,
    mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.mpr (Real.log_le_log ha hab)),Real.log_le_log ha hab]

theorem dir_coeff (hn : 3 ≤ n) (x : ℝ) : |(7 + W n x)/16| ≤ 1 := by
  have hw : 0 < W n x ∧ W n x ≤ 1 := weight_bounds hn _
  rw [abs_of_nonneg (by linarith only [hw.1] : 0 ≤ (7 + W n x)/16)]
  linarith only [hw.2]

theorem direction_bound (hn : 3 ≤ n) (ha : 1 < a) (j : Fin (dim n)) :
    |direction n a j| ≤ 3 := by
  have hl := (Real.log_pos ha).le
  rw [direction]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith only [mul_le_mul (dir_coeff hn a) (smooth_bound n hl j) (abs_nonneg _) zero_le_one,
    abs_sub (path n (log a+1) j) (path n (log a) j),path_bound n hl j,
    path_bound n (by positivity : 0 ≤ log a+1) j]

theorem Mature.direction_lip (h : Mature p n) (ha : 1 < a) (hab : a ≤ b)
    (j : Fin (dim n)) : |direction n b j - direction n a j| ≤ 7 * (log b - log a) := by
  have ha' := zero_lt_one.trans ha
  have hl := Real.log_pos ha
  have he := Real.log_le_log ha' hab
  have hc : |(7 + W n b)/16 - (7 + W n a)/16| ≤ log b - log a := by
    rw [abs_sub_comm,abs_of_nonneg (by linarith only [h.W_anti ha' hab] :
      0 ≤ (7 + W n a)/16 - (7 + W n b)/16)]
    linarith only [h.W_lip ha' hab,he]
  have hu := product_change (dir_coeff h.horizon b) (smooth_bound n hl.le j)
    (smooth_lip n hl he j) hc
  have hv := path_lip n (by positivity : 0 ≤ log a+1) (add_le_add_left he 1) j
  rw [direction,direction]
  exact abs_le.mpr ⟨by linarith only [abs_le.mp hu,abs_le.mp hv,abs_le.mp (path_lip n hl.le he j)],
    by linarith only [abs_le.mp hu,abs_le.mp hv,abs_le.mp (path_lip n hl.le he j)]⟩

end LastIterate.Lower.Construction
