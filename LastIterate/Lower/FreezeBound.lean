module

public import LastIterate.Lower.Freeze

/-!
# Uniform bound on the error from freezing all records

The time interval contributes at most a factor of N divided by the padding.
The exponent 2100 in this ratio is smaller than the exponent 2300 in the
floor. This leaves a uniform margin even for consecutive queries.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Filter Finset

variable {n t s : ℕ} {p : Params}

private theorem upper_log {m : ℝ} (hm : 1000000000000 ≤ m) (hl : 1 ≤ log m) :
    log 2 + 10000 * (m+1) * log (m+1) ≤ 10100 * m * log m := by
  have h0 : 0 < m := by linarith only [hm]
  have h1 : m * (log (m+1) - log m) ≤ 1 := log_step h0
    (le_add_of_nonneg_right zero_le_one) le_rfl
  have h2 : log (m+1) - log m ≤ 1 := by
    by_contra! hn
    linarith only [hm, h1, mul_le_mul_of_nonneg_left hn.le h0.le]
  linarith only [h1, h2, mul_le_mul_of_nonneg_right hm (zero_le_one.trans hl),
    hl, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem Mature.size (h : Mature p n) :
    N n ≤ (stages n)^(10100 * stages n) := by
  have hm := h.many
  have hi := h.pos
  have hN : 0 < N n := hi.trans_le (Nat.le_add_right _ _)
  have h0 : 0 < stages n := by omega
  have hu : N n ≤ 2 * (stages n + 1)^(10000 * (stages n+1)) := by
    have hh := stages_upper hm
    have hp := pad_le hi
    unfold N
    omega
  have he := Real.log_le_log (by positivity : 0 < (N n:ℝ)) (Nat.cast_le.mpr hu)
  have hz : (N n:ℝ) ≤ ((stages n)^(10100 * stages n) : ℕ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    push_cast at he ⊢
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at he
    rw [Real.log_pow]
    push_cast at he ⊢
    apply he.trans
    apply upper_log h.big
    have hw := h.wide
    unfold B width at hw
    linarith only [hw]
  exact_mod_cast hz

theorem Mature.ratio_bound (h : Mature p n) :
    N n ≤ pad n * stages n^(2100 * stages n) := by
  apply h.size.trans
  apply le_trans _ (Nat.mul_le_mul_right _ (pad_lower h.pos))
  rw [← pow_add, show 8000 * stages n + 2100 * stages n = 10100 * stages n by omega]

private theorem small_constant {m c L : ℝ} (hm : 1000000000000 ≤ m)
    (hc : 0 ≤ c) (hc' : c ≤ 3 * L) (hl : 0 ≤ L) (hl' : L ≤ 1000 * m^2) :
    32768 * L^2 * ((c+3) * (3 * (10000 * m^5))) ≤ m^14 := by
  have h1 : 1 ≤ m := by linarith only [hm]
  have h2 : c + 3 ≤ 4000 * m^2 := by
    linarith only [hc', hl', one_le_pow₀ (n := 2) h1]
  have h3 := mul_le_mul (pow_le_pow_left₀ hl hl' 2) h2
    (by positivity) (by positivity)
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000000000000) hm 3
  have h0 := zero_le_one.trans h1
  linarith only [mul_le_mul_of_nonneg_right h3 (pow_nonneg h0 5),
    mul_le_mul_of_nonneg_right h4 (pow_nonneg h0 11), pow_nonneg h0 11]

theorem Mature.freeze_coeff (h : Mature p n) :
    ((count n:ℝ)+3) * (3 * floorCoeff n * motion n) ≤ 1 / (32768 * L n^2) := by
  have hp := pad_pos h.pos
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hm := h.many
  have hm0 : 0 < stages n := by omega
  have h1 := small_constant h.big (Nat.cast_nonneg _) (count_le h.horizon) hl.le h.log_small
  have h2 : stages n^14 * N n ≤ stages n^(2300*stages n) * pad n := by
    apply (Nat.mul_le_mul_left _ h.ratio_bound).trans
    rw [mul_left_comm, ← pow_add, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hm0 (by omega))
  have h3 : (stages n:ℝ)^14 * N n ≤ (stages n:ℝ)^(2300*stages n) * pad n := by
    exact_mod_cast h2
  have h4 := (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (N n))).trans h3
  rw [motion, floorCoeff, step]
  field_simp
  linarith only [h4]

theorem Mature.freeze_error (h : Mature p n) (hp : Allowed p) (ht : t < n) (hs : s < n) :
    |∑ i, (data p n).cost i t s - ∑ i, (data p n).frozenCost i t s| ≤
      spanLog n s t / (32768 * L n^2) := by
  apply (h.freeze_sum hp ht hs).trans
  simpa only [div_eq_inv_mul, mul_one] using
    mul_le_mul_of_nonneg_right h.freeze_coeff (spanLog_nonneg n s t)

theorem Mature.quarter (h : Mature p n) (ht : t < n) (hs : s < n) :
    spanLog n s t / (16384 * L n^2) ≤ (data p n).allowance n t s / 4 := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hk : (data p n).k = 1/64/L n := rfl
  rcases le_or_gt s t with hh | hh
  · have hd := Real.log_le_log (zero_lt_one.trans_le (r_ge h.pos ht))
      (time_antitone n (Nat.succ_le_succ hh))
    rw [allowance_backward _ hh, hk, spanLog, abs_of_nonneg (sub_nonneg.mpr hd)]
    apply (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
    exact le_of_eq (by ring)
  have hd := Real.log_le_log (zero_lt_one.trans_le (r_ge h.pos hs))
    (time_antitone n (Nat.succ_le_succ hh.le))
  have hv := le_min zero_le_one (sub_nonneg.mpr hd)
  rw [allowance_forward _ hh, hk, spanLog, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hd)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (log_ge h.horizon) hv, hv]

end LastIterate.Lower.Construction
