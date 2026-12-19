module

public import LastIterate.Lower.Height

/-!
# Variation of a geometric record with moving width

When the width is at most half of the floor width, the slower geometric tail
absorbs the derivative factor uniformly in the age. The estimate below uses
a recurrence and holds for finite steps.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t : ℕ} {x y w v U d : ℝ}

theorem Q_mono (hw : 0 < w) (hv : w ≤ v) : Q w ≤ Q v :=
  sub_le_sub_left (one_div_le_one_div_of_le hw hv) _

theorem Q_vary (hw : 1 ≤ w) (hx : 0 ≤ x) (hxy : x ≤ y) (hu : 2 * (w * exp y) ≤ U)
    (j : ℕ) : |Q (w * exp x)^j - Q (w * exp y)^j| ≤ 2 * (y-x) * Q U^j := by
  let a := w * exp x
  let b := w * exp y
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le hw (Real.one_le_exp hx)
  have ha0 := zero_lt_one.trans_le ha
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) (zero_le_one.trans hw)
  have hb := ha0.trans_le hab
  have hU : 2 * b ≤ U := hu
  have hU' : b ≤ U := by linarith only [hb, hU]
  have hq := (q_bounds ha).1
  have hq' := (q_bounds (ha.trans hab)).1
  have hqU := (q_bounds ((ha.trans hab).trans hU')).1
  have hdiff : Q b - Q a ≤ (y-x) * (1/a) := by
    have hr : 1 / b = exp (x-y) * (1/a) := by
      unfold a b
      rw [Real.exp_sub]
      have hw' := zero_lt_one.trans_le hw
      field_simp
    unfold Q
    rw [hr]
    linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y))
      (by positivity : 0 ≤ 1/a)]
  have hgap : 1 / a ≤ 2 * (Q U - Q a) := by
    have hr := one_div_le_one_div_of_le (by positivity : 0 < 2*a)
      (by linarith only [hab, hU] : 2*a ≤ U)
    rw [show 1 / (2*a) = (1/a)/2 by ring] at hr
    unfold Q
    linarith only [hr]
  change |Q a ^ j - Q b ^ j| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hq (Q_mono ha0 hab) j)), neg_sub]
  induction j with
  | zero => simp; linarith only [hxy]
  | succ j ih =>
    have hh := hdiff.trans (mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hxy))
    rw [pow_succ, pow_succ, pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ih hq,
      mul_le_mul (pow_le_pow_left₀ hq' (Q_mono hb hU') j) hh (sub_nonneg.mpr (Q_mono ha0 hab))
        (pow_nonneg hqU j)]

theorem Q_vary_abs (hw : 1 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxU : 2 * (w * exp x) ≤ U) (hyU : 2 * (w * exp y) ≤ U)
    (hU : 1 ≤ U) (hd : |x-y| ≤ d) (j : ℕ) :
    |Q (w * exp x)^j - Q (w * exp y)^j| ≤ 2 * d * Q U^j := by
  have hu := pow_nonneg (q_bounds hU).1 j
  rcases le_total x y with h | h
  · exact (Q_vary hw hx h hyU j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hd).2 (by norm_num)) hu)
  rw [abs_sub_comm]
  exact (Q_vary hw hy h hxU j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hd).1 (by norm_num)) hu)

theorem pad_lower (hn : 0 < n) : stages n ^ (8000*stages n) ≤ pad n := by
  apply Nat.le_floor
  have hh : (stages n:ℝ) ^ (10000*stages n) ≤ (n:ℝ) := by exact_mod_cast stages_lower hn
  apply le_trans _ (Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 4/5))
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    show ((10000 * stages n:ℕ):ℝ) * (4/5) = ((8000 * stages n:ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast]

/-- The common factor for estimates across one step. -/
noncomputable def step (n : ℕ) := 1 / (pad n:ℝ)
noncomputable def tail (n j : ℕ) := Q (wmax n)^j

theorem step_nonneg (n : ℕ) : 0 ≤ step n := by unfold step; positivity

theorem tail_nonneg (hm : 2 ≤ stages n) (j : ℕ) : 0 ≤ tail n j :=
  pow_nonneg (q_bounds (wmax_ge hm)).1 j

theorem floor_budget (hn : 0 < n) (hm : 2 ≤ stages n) (j : ℕ) :
    10000 * (stages n:ℝ)^5 * step n * tail n j ≤
      floorCoeff n * (1 - Q (wmax n))^2 * Q (wmax n)^j / 2 := by
  have hp := pad_pos hn
  have hm0 : 0 < stages n := by omega
  have h1 : 20000 * stages n^5 * stages n^(2300*stages n) * (stages n^(2700*stages n))^2 ≤
      pad n := by
    have hh : 20000 ≤ stages n^15 :=
      (by decide : 20000 ≤ 2^15).trans (Nat.pow_le_pow_left hm _)
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)))
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    exact (Nat.pow_le_pow_right hm0 (by omega)).trans (pad_lower hn)
  have h2 : 20000 * (stages n:ℝ)^5 * (stages n:ℝ)^(2300*stages n) * wmax n^2 ≤ pad n := by
    unfold wmax
    exact_mod_cast h1
  rw [mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (tail_nonneg hm j)
  have hw := zero_lt_one.trans_le (wmax_ge hm)
  rw [Q, sub_sub_cancel, step, floorCoeff]
  field_simp
  linarith only [h2]

theorem moving_width (hn : 0 < n) (hm : 2 ≤ stages n) (hB : 400 ≤ B n)
    (hx : x ≤ L n / B n) : 2 * (wmin n * exp x) ≤ wmax n := by
  have hm' : (2:ℝ) ≤ stages n := by exact_mod_cast hm
  have h0 : (0:ℝ) < stages n := by linarith only [hm']
  have hb := B_pos hm
  have hx' : x ≤ 1000 * stages n := by
    apply hx.trans
    exact (div_le_iff₀ hb).mpr (log_upper hn hm)
  have hu := Real.log_le_log (by norm_num) hm'
  unfold B width at hB
  unfold wmin wmax
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_exp]
  push_cast
  linarith only [hu, hx', mul_le_mul_of_nonneg_left hB h0.le,
    mul_le_mul_of_nonneg_right hm' (Real.log_natCast_nonneg (stages n)), h0]

theorem fixed_width (hm : 2 ≤ stages n) {i : ℕ} (hi : i ≤ 5 * stages n) :
    wmin n * 4^i ≤ wmax n := by
  have hm0 : 0 < stages n := by omega
  have hh : 4 ≤ stages n ^ 2 := Nat.pow_le_pow_left hm 2
  have he := Nat.mul_le_mul_left (stages n^(2400*stages n)) (Nat.pow_le_pow_left hh i)
  rw [← pow_mul, ← pow_add] at he
  unfold wmin wmax
  exact_mod_cast he.trans (Nat.pow_le_pow_right hm0
    (show 2400*stages n+2*i ≤ 2700*stages n by omega))

theorem fixed_tail (hm : 2 ≤ stages n) {i : ℕ} (hi : i ≤ 5 * stages n) (j : ℕ) :
    Q (wmin n * 4^i)^j ≤ tail n j := by
  have hw := zero_lt_one.trans_le (wmin_ge hm)
  exact pow_le_pow_left₀ (fixed_q hm i).1 (Q_mono (by positivity) (fixed_width hm hi)) j

theorem clip_lip (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

theorem r_step (n t : ℕ) : r n t = r n (t+1)+1 := by unfold r; push_cast; ring

theorem pad_le_time (ht : t ≤ n) : (pad n:ℝ) ≤ r n t := by
  have hh : (t:ℝ) ≤ n := by exact_mod_cast ht
  unfold r N
  push_cast
  linarith

theorem truncated_log_le (hn : 3 ≤ n) (ht : t ≤ n) {k : ℕ} (hk : k ≤ N n) :
    max (log (k / r n t)) 0 ≤ L n := by
  have hr := r_ge (by omega) ht
  apply max_le _ (zero_le_one.trans (log_ge hn))
  rcases k.eq_zero_or_pos with he | he
  · simpa [he] using zero_le_one.trans (log_ge hn)
  have hr' := zero_lt_one.trans_le hr
  exact Real.log_le_log (by positivity) ((div_le_self (Nat.cast_nonneg k) hr).trans
    (by exact_mod_cast hk))

theorem truncated_log_step (ht : t < n) (k : ℕ) :
    |max (log (k / r n t)) 0 - max (log (k / r n (t+1))) 0| ≤ step n := by
  have hn : 0 < n := by omega
  have hp := pad_pos hn
  have hr := zero_lt_one.trans_le (r_ge hn ht)
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rcases k.eq_zero_or_pos with he | he
  · simpa [he] using step_nonneg n
  rw [r_step n t, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), sub_sub_sub_cancel_left,
    abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hr (le_add_of_nonneg_right zero_le_one))),
    neg_sub, ← Real.log_div (by positivity) hr.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  rw [add_div, div_self hr.ne']
  linarith only [one_div_le_one_div_of_le (by positivity : (0:ℝ) < pad n) (pad_le_time ht),
    show step n = 1 / pad n from rfl]

theorem ramp_step (ht : t < n) (a : ℝ) (hd : 1 ≤ d) :
    |clip ((ξ n t - a) / d) - clip ((ξ n (t+1) - a) / d)| ≤ step n := by
  apply (clip_lip _ _).trans
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (zero_lt_one.trans_le hd)]
  exact (div_le_self (abs_nonneg _) hd).trans (truncated_log_step ht (M₀ n))

end LastIterate.Lower.Construction
