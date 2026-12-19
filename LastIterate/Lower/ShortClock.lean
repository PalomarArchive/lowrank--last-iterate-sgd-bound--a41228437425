module

public import LastIterate.Lower.ClockRemainder

/-!
# The quadratic short-interval bound, including the clipped endpoint
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params} {a b : ℝ}

theorem Mature.short_integral (h : Mature p n) (hp : Allowed p) (ha : 1 < a) (hb : 1 < b)
    (hd : |log b-log a| ≤ 1) (he : a+1 ≤ b ∨ b+1 ≤ a) :
    |(∫ x in a..b, energy p n x) - smoothProduct p n a b (a+1)| ≤
      1228800 * p.ρ * W n a * |log b-log a|^2 := by
  rw [← h.remainder_integral hp ha hb,← Real.norm_eq_abs]
  have hh (x : ℝ) (hx : x ∈ Set.uIoc a b) :
      ‖clockRemainder p n a x‖ ≤ 76800 * (A p n a / a)^2 * |log b-log a| := by
    rw [Real.norm_eq_abs]
    exact h.remainder_point hp ha hb hd he ⟨hx.1.le,hx.2⟩
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans
  apply (mul_le_mul_of_nonneg_left (short_length (zero_lt_one.trans ha) (zero_lt_one.trans hb) hd)
    (by positivity : 0 ≤ 76800 * (A p n a / a)^2 * |log b-log a|)).trans
  have ha' := zero_lt_one.trans ha
  rw [div_pow,h.radius_sq hp ha']
  exact le_of_eq (by field_simp; ring)

theorem Mature.smooth_short (h : Mature p n) (hp : Allowed p)
    (ht : t < n) (hs : s < n) (ha : 0 < y n (t+1)) (hd : lateDistance n t s ≤ 1) :
    |smoothGain p n t s| ≤ 1228800 * p.ρ * weight n (y n (t+1)) * lateDistance n t s ^ 2 := by
  rw [h.smooth_integral hp ht hs,clock_next (h.clock_active ht ha)]
  have he : |log (clockTime n (s+1)) - log (clockTime n (t+1))| = lateDistance n t s := by
    rw [h.clock_diff hs ht,abs_sub_comm,lateDistance]
  rw [← he,← h.clock_weight ht]
  rw [← he] at hd
  rcases lt_trichotomy (clockTime n (t+1)) (clockTime n (s+1)) with hh | hh | hh
  · exact h.short_integral hp (h.clock_gt ht) (h.clock_gt hs) hd (.inl (clock_spacing hh))
  · simp [hh,smoothProduct,pairing]
  exact h.short_integral hp (h.clock_gt ht) (h.clock_gt hs) hd (.inr (clock_spacing hh))

theorem mass_right (hn : 3 ≤ n) (hab : a ≤ b) : weightMass n a b ≤ weight n b * (b-a) := by
  have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    ((weight_cont hn).intervalIntegrable _ _) (intervalIntegrable_const (c := weight n b))
    (fun _ hx ↦ weight_mono hn hx.2)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hh
  exact hh

theorem Mature.smooth_edge (h : Mature p n) (hp : Allowed p)
    (ht : t < n) (hs : s < n) (ha : y n (t+1) = 0) (hd : lateDistance n t s ≤ 1) :
    -(450 * p.ρ / L n * min 1 (distance n t s)) ≤ smoothGain p n t s := by
  have hu : y n (s+1) ≤ min 1 (distance n t s) := by
    have hh := le_min hd (h.lateDistance_le ht hs)
    rwa [lateDistance,ha,sub_zero,abs_of_nonneg (y_nonneg n _)] at hh
  have hh := weight_close h.horizon (a := 0)
    (show y n (s+1) ≤ 0+4 by linarith only [hu,min_le_left (1:ℝ) (distance n t s)])
  rw [weight_zero] at hh
  have he : y n (t+1) ≤ y n (s+1) := ha.le.trans (y_nonneg n _)
  have hf := h.forward_energy hp ht hs he
  have hv := mass_right h.horizon he
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hy := mul_le_mul hh hu (y_nonneg n _) (by positivity)
  rw [ha,sub_zero] at hv
  rw [ha] at hf
  rw [h.smooth_integral hp ht hs,inactive_product p s (h.clock_inactive ht ha),sub_zero]
  apply le_trans _ hf
  have hr := mul_le_mul_of_nonneg_left (hv.trans hy) hp.rho.1
  simp only [div_eq_mul_inv] at hr ⊢
  linarith only [hr]

end LastIterate.Lower.Construction
