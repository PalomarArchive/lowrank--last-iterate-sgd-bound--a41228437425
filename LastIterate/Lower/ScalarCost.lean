module

public import LastIterate.Lower.Boundary

/-!
# Removing the scalar clock from the two-depth problem

The scalar coordinate helps in the forward direction. In the final interval
its entire backward cost is at most half the logarithmic allowance, including
comparisons across the jump of the decrement.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {n t s : ℕ} {p : Params}

noncomputable def scalarCost (n t s : ℕ) :=
  (r n (t+1) - r n (s+1)) / N n +
    decrement n (t+1) * (scalar n (s+1) - scalar n (t+1))

theorem scalarCost_self (n t : ℕ) : scalarCost n t t = 0 := by simp [scalarCost]

theorem scalarCost_step (n t s : ℕ) :
    scalarCost n t s - scalarCost n t (s+1) =
      decrement n (t+1) * decrement n (s+2) - 1 / N n := by
  unfold scalarCost
  rw [← scalar_step n (s+1), r_step n (s+1)]
  ring

theorem decrement_product (n t s : ℕ) :
    1 / (N n:ℝ) ≤ decrement n t * decrement n s ∧
    decrement n t * decrement n s ≤ (1+(stages n:ℝ)^4)^2 / N n := by
  unfold decrement
  rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have h (i : ℕ) :
      (if r n i ≤ (M₀ n:ℝ) / (stages n:ℝ)^100 then (stages n:ℝ)^4 else 0) ∈
        Set.Icc (0:ℝ) ((stages n:ℝ)^4) := by
    split <;> exact ⟨by positivity, by simp⟩
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (h t).1)
      (le_add_of_nonneg_right (h s).1)
  rw [sq]
  refine div_le_div_of_nonneg_right (mul_le_mul (add_le_add_right (h t).2 _)
    (add_le_add_right (h s).2 _) (add_nonneg zero_le_one (h s).1) (by positivity)) (by positivity)

theorem scalarCost_forward (n : ℕ) (hs : t ≤ s) :
    scalarCost n t s ≤ 0 := by
  induction s, hs using Nat.le_induction with
  | base => exact (scalarCost_self _ _).le
  | succ j _ ih =>
    linarith only [ih, scalarCost_step n t j, (decrement_product n (t+1) (j+2)).1]

theorem scalarCost_backward (n : ℕ) (hs : s ≤ t) :
    scalarCost n t s ≤ (1+(stages n:ℝ)^4)^2 / N n * (r n (s+1) - r n (t+1)) := by
  have aux (a b : ℕ) (hab : a ≤ b) : scalarCost n t a - scalarCost n t b ≤
      (1+(stages n:ℝ)^4)^2 / N n * (r n (a+1) - r n (b+1)) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      rw [r_step n (j+1)] at ih
      linarith only [ih, scalarCost_step n t j, (decrement_product n (t+1) (j+2)).2,
        show 0 ≤ 1/(N n:ℝ) by positivity]
  simpa only [scalarCost_self, sub_zero] using aux s t hs

theorem Mature.scalar_scale (h : Mature p n) :
    (1+(stages n:ℝ)^4)^2 / N n * M₀ n ≤ (data p n).k^2 / 2 := by
  have hN : 0 < N n := h.pos.trans_le (Nat.le_add_right _ _)
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hu : (1+(stages n:ℝ)^4)^2 ≤ (2*(stages n:ℝ)^4)^2 :=
    pow_le_pow_left₀ (by positivity) (by
      linarith only [show 1 ≤ (stages n:ℝ)^4 from one_le_pow₀ h.one_le]) 2
  have h1 := mul_le_mul hu (pow_le_pow_left₀ hl.le h.log_small 2)
    (sq_nonneg _) (sq_nonneg _)
  have h2 : 8192 * ((1+(stages n:ℝ)^4)^2 * L n^2) ≤ (stages n:ℝ)^13 := by
    linarith only [h1, mul_le_mul_of_nonneg_right h.big (pow_nonneg
      (Nat.cast_nonneg (α := ℝ) (stages n)) 12), show 0 ≤ (stages n:ℝ)^12 by positivity]
  have h3 : (stages n:ℝ)^13 * M₀ n ≤ N n := by
    have hm := h.many
    exact_mod_cast (Nat.mul_le_mul_right (M₀ n)
      (Nat.pow_le_pow_right (by omega : 0 < stages n)
        (show 13 ≤ 100 * stages n by omega))).trans
      (Nat.mul_div_le (N n) ((stages n)^(100*stages n)))
  change _ ≤ (1/64/L n)^2 / 2
  field_simp
  linarith only [h3, mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (M₀ n))]

theorem log_distance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b - a ≤ b * (log b - log a) := by
  have he := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at he
  have hu := mul_le_mul_of_nonneg_left he hb.le
  rw [mul_sub b (a/b), mul_div_cancel₀ _ hb.ne'] at hu
  linarith only [hu]

theorem Mature.scalar_absorbed (h : Mature p n) (ht : t < n)
    (hs : cutoff n ≤ s) (hst : s ≤ t) :
    scalarCost n t s ≤ (data p n).allowance n t s / 2 := by
  have ha := zero_lt_one.trans_le (r_ge h.pos ht)
  have hb := time_antitone n (Nat.succ_le_succ hst)
  apply (scalarCost_backward n hst).trans
  apply (mul_le_mul_of_nonneg_left (log_distance ha (ha.trans_le hb)) (by positivity)).trans
  rw [← mul_assoc, allowance_backward _ hst, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h.scalar_scale)
    (sub_nonneg.mpr (Real.log_le_log ha hb))
  exact mul_le_mul_of_nonneg_left (h.after hs) (by positivity)

end LastIterate.Lower.Construction
