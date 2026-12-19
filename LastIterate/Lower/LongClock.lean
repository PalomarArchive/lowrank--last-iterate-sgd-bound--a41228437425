module

public import LastIterate.Lower.RemoteClock

/-!
# Long comparisons for the smoothed clock
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params}

theorem Mature.clock_active (h : Mature p n) (ht : t ≤ n) (he : 0 < y n t) :
    clockTime n t < M n := by
  apply (Real.log_lt_log_iff (zero_lt_one.trans (h.clock_gt ht))
    (zero_lt_one.trans h.M_large)).mp
  rw [h.clock_log ht]
  exact sub_lt_self _ he

theorem Mature.clock_inactive (h : Mature p n) (ht : t ≤ n) (he : y n t = 0) :
    clockTime n t = M n := by
  apply (clockTime_le n t).eq_or_lt.resolve_right
  intro hx
  have hh := Real.log_lt_log (zero_lt_one.trans (h.clock_gt ht)) hx
  rw [h.clock_log ht,he,sub_zero] at hh
  exact (lt_irrefl _ hh)

theorem inactive_product (p : Params) (s : ℕ) (he : clockTime n (t+1) = M n) :
    smoothProduct p n (clockTime n (t+1)) (clockTime n (s+1)) (clockTime n t) = 0 := by
  have hh : clockTime n (t+1) ≤ clockTime n t := (min_time n t (M n)).1
  rw [le_antisymm ((clockTime_le n t).trans he.ge) hh]
  simp [smoothProduct,pairing]

theorem Mature.smooth_forward (h : Mature p n) (hp : Allowed p)
    (ht : t < n) (hs : s < n) (hd : 1 ≤ y n (s+1) - y n (t+1)) :
    -(1500 * p.ρ * weightMass n (y n (t+1)) (y n (s+1))) ≤ smoothGain p n t s := by
  have he : y n (t+1) ≤ y n (s+1) := by linarith only [hd]
  have hw := (weight_bounds h.horizon (y n (t+1))).1.le
  have hu : weight n (y n (t+1)) ≤ weightMass n (y n (t+1)) (y n (s+1)) := by
    apply le_trans _ (mass_bounds h.horizon he).1
    exact le_mul_of_one_le_right hw hd
  have hh : smoothProduct p n (clockTime n (t+1)) (clockTime n (s+1)) (clockTime n t) ≤
      1275 * p.ρ * weight n (y n (t+1)) := by
    rcases (clockTime_le n (t+1)).eq_or_lt with ha | ha
    · rw [inactive_product p s ha]
      exact mul_nonneg (mul_nonneg (by norm_num) hp.rho.1) hw
    rw [clock_next ha,← h.clock_weight ht]
    exact h.product_bound hp (h.clock_gt ht) (h.clock_gt hs)
      (by linarith only [h.clock_diff hs ht,hd])
  rw [h.smooth_integral hp ht hs]
  linarith only [hh,h.forward_energy hp ht hs he, mul_le_mul_of_nonneg_left hu hp.rho.1]

theorem Mature.smooth_backward (h : Mature p n) (hp : Allowed p)
    (ht : t < n) (hs : s < n) (he : y n (s+1) < y n (t+1)) :
    p.ρ * weight n (y n (t+1)) * (exp (lateDistance n t s / 8) / 640 - 1300) ≤
      smoothGain p n t s := by
  have ha := h.clock_active ht ((y_nonneg n _).trans_lt he)
  have hN : log (clockTime n (s+1)) ≤ L n :=
    (Real.log_le_log (zero_lt_one.trans (h.clock_gt hs)) (min_le_left _ _)).trans (h.time_L hs)
  have hh := h.back_product hp (h.clock_gt ht) (h.clock_gt hs) hN
  rw [h.clock_diff hs ht,h.clock_weight ht] at hh
  rw [h.smooth_integral hp ht hs,clock_next ha,lateDistance,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr he.le)]
  linarith only [hh,h.backward_energy ht hs he.le]

end LastIterate.Lower.Construction
