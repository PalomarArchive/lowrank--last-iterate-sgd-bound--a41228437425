module

public import LastIterate.Lower.SmoothSeparation

/-!
# The early clock for separated depths

The increment of the square root more than compensates for the decay
of the negative correlation. The resulting exponential is in log time.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {n s t : ℕ} {a b : ℝ} {p : Params}

theorem log_shift (ha : 1 ≤ a) : log (a+1) ≤ log a + 1 := by
  have ha' := zero_lt_one.trans_le ha
  have hh := log_step ha' (le_add_of_nonneg_right zero_le_one) (le_refl (a+1))
  have hv := Real.log_le_log ha' (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  linarith only [hh, mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hv)]

theorem root_step (ha : 1 ≤ a) : 1 / (3 * √a) ≤ √(a+1) - √a := by
  have ha' := zero_lt_one.trans_le ha
  have he : √(a+1) ≤ 2 * √a := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt ha'.le]
    exact ⟨by positivity, by linarith only [ha]⟩
  have hh := Real.sqrt_le_sqrt (show a ≤ a+1 by linarith)
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hh), Real.sq_sqrt ha'.le,
    Real.sq_sqrt (by positivity : 0 ≤ a+1)]

theorem root_ratio (ha : 0 < a) (hb : 0 < b) :
    √b / √a = exp ((log b - log a)/2) := by
  rw [Real.exp_half, Real.exp_sub, Real.exp_log ha, Real.exp_log hb, Real.sqrt_div hb.le]

theorem growth (ha : 1 ≤ a) (hb : 0 < b) :
    exp ((log b - log a)/4) / 3 ≤
      (√(a+1)-√a) * √b * exp (-(log b-log a)/4) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (root_step ha) (sqrt_nonneg b)) (Real.exp_pos _).le)
  rw [show 1/(3*√a) * √b = (√b / √a) / 3 by ring,
    root_ratio (zero_lt_one.trans_le ha) hb, div_mul_eq_mul_div, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

noncomputable def rawPath (n : ℕ) (a : ℝ) (i : Fin (dim n)) := √a * path n (log a) i

theorem raw_far (ha : 1 ≤ a) (hb : 0 < b) (hN : log b ≤ L n)
    (hd : 3 ≤ log b - log a) :
    pairing (fun j ↦ rawPath n (a+1) j - rawPath n a j) (rawPath n b) ≤
      -exp ((log b - log a)/4) / 120 := by
  have hv : log b ≤ L n + 1 := by linarith only [hN]
  have h0 := zero_lt_one.trans_le ha
  have hh := path_order (Real.log_nonneg ha)
    (Real.log_le_log h0 (le_add_of_nonneg_right zero_le_one)) hv
    (by linarith only [log_shift ha, hd])
  have hy := path_separate (Real.log_nonneg ha) hv (by linarith only [hd])
  have hu := Real.sqrt_le_sqrt (show a ≤ a+1 by linarith)
  unfold rawPath
  rw [pairing_sub, pairing_scale, pairing_scale]
  linarith only [growth ha hb, mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ √(a+1) * √b), mul_le_mul_of_nonneg_left hy
    (mul_nonneg (sub_nonneg.mpr hu) (sqrt_nonneg b))]

theorem Mature.time_L (h : Mature p n) (ht : t ≤ n) : log (r n t) ≤ L n :=
  Real.log_le_log (zero_lt_one.trans_le (r_ge h.pos ht)) (sub_le_self _ (Nat.cast_nonneg _))

theorem Mature.early_far (h : Mature p n) (hp : Allowed p) (ht : t < n)
    (hs : s < n) (hc : cutoff n ≤ s) (hd : 3 ≤ log (r n (s+1)) - log (r n (t+1))) :
    cross (earlyClock p n) t s ≤ 1 -
      p.γ / L n * exp ((log (r n (s+1)) - log (r n (t+1)))/4) / 120 := by
  have ha := r_ge h.pos ht
  have hb := zero_lt_one.trans_le (r_ge h.pos hs)
  have hv : r n (t+1) < r n (s+1) :=
    (Real.log_lt_log_iff (zero_lt_one.trans_le ha) hb).mp (by linarith only [hd])
  have hh : s+1 ≤ t := by
    by_contra! he
    exact hv.not_ge (time_antitone n (Nat.succ_le_succ (by omega : t ≤ s)))
  have hm := (time_antitone n hh).trans (h.after hc)
  have he (u : ℕ) (hu : r n u ≤ M₀ n) (j : Fin (dim n)) :
      earlyClock p n u j = √(p.γ / L n) * rawPath n (r n u) j := by
    rw [earlyClock, min_eq_left hu, rawPath, mul_assoc]
  have hq : 0 ≤ p.γ / L n := div_nonneg hp.gamma.1 (zero_le_one.trans (log_ge h.horizon))
  have hx : (∑ j, (earlyClock p n t j - earlyClock p n (t+1) j) * earlyClock p n (s+1) j) ≤
      -(p.γ / L n * exp ((log (r n (s+1)) - log (r n (t+1)))/4) / 120) := by
    simp only [he _ hm, he _ (hv.le.trans (h.after hc)), he _ (h.after hc),
      r_step n t, ← mul_sub, mul_mul_mul_comm (√(p.γ / L n)) _ (√(p.γ / L n)),
      Real.mul_self_sqrt hq, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left (raw_far ha hb (h.time_L hs) hd) hq).trans
      (le_of_eq (by ring))
  simp only [cross, mul_sub, sum_sub_distrib]
  linarith only [hx, h.early_self hp ht]

end LastIterate.Lower.Construction
