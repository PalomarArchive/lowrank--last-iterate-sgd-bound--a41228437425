module

public import LastIterate.Lower.Early

/-!
# Self products of the late clock and the rotating planes

The clock uses the velocity estimate from the height calculation. On a rotation
the change of the switch is bounded using the current time, since that switch is
already constant when the remaining time is smaller than the scale.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t : ℕ}

theorem A_le (hn : 3 ≤ n) (hp : Bounded p) {x : ℝ} (hx : 0 ≤ x) : A p n x ≤ √x := by
  have hw : W n x ≤ 1 := (weight_bounds hn _).2
  exact Real.sqrt_le_sqrt ((mul_le_of_le_one_right (mul_nonneg hp.rho.1 hx) hw).trans
    (mul_le_of_le_one_left hx hp.rho.2))

theorem late_step_norm (hn : 3 ≤ n) (hp : Bounded p) {a b : ℝ}
    (ha : 1 < a) (hab : a < b) (hb : b ≤ M n) (hu : b ≤ a+1) (j : Fin (dim n)) :
    |latePath p n b j - latePath p n a j| ≤ 15 / √a := by
  let f (x : ℝ) := latePath p n x j
  have ha' := zero_lt_one.trans ha
  have hM : 0 < M n := by exact_mod_cast (ha'.trans hab).trans_le hb
  have hd (x : ℝ) (hx : 1 < x) : DifferentiableAt ℝ f x := by
    have hx' := zero_lt_one.trans hx
    exact ((A_deriv hn hM hp hx').mul
      ((smooth_deriv n j (Real.log_pos hx)).comp x (Real.hasDerivAt_log hx'.ne'))).differentiableAt
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f hab
    (fun x hx ↦ (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (ha.trans hx.1)).differentiableWithinAt)
  have hc' := ha'.trans hc.1
  have hh : |deriv f c| ≤ 15 * (A p n c / c) :=
    (single_le_sum (f := fun i ↦ |deriv (fun x ↦ latePath p n x i) c|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ j)).trans (late_speed hn hM hp (ha.trans hc.1))
  have he' := (eq_div_iff (sub_pos.mpr hab).ne').mp he
  change |f b - f a| ≤ 15 / √a
  rw [← he', abs_mul, abs_of_pos (sub_pos.mpr hab)]
  apply ((mul_le_of_le_one_right (abs_nonneg _) (by linarith only [hu] :
    b-a ≤ 1)).trans hh).trans
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (A_le hn hp hc'.le) hc'.le) (by norm_num : (0:ℝ) ≤ 15)).trans
  rw [← mul_div_assoc, div_le_div_iff₀ hc' (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc.1.le)
    (Real.sqrt_nonneg c)).trans (Real.mul_self_sqrt hc'.le).le

theorem latePath_le (hn : 3 ≤ n) (hp : Bounded p) {a : ℝ}
    (ha : 1 < a) (j : Fin (dim n)) : |latePath p n a j| ≤ √a := by
  change |A p n a * smoothPath n (log a) j| ≤ _
  rw [abs_mul, abs_of_nonneg (show 0 ≤ A p n a from sqrt_nonneg _)]
  exact (mul_le_of_le_one_right (sqrt_nonneg _) (smooth_bound n (Real.log_pos ha).le j)).trans
    (A_le hn hp (zero_lt_one.trans ha).le)

theorem late_step_bound (hn : 3 ≤ n) (hp : Bounded p) {a b : ℝ}
    (ha : 1 < a) (hab : a < b) (hb : b ≤ M n) (hu : b ≤ a+1) (j : Fin (dim n)) :
    |(latePath p n b j - latePath p n a j) * latePath p n a j| ≤ 15 := by
  have ha' := zero_lt_one.trans ha
  rw [abs_mul]
  apply (mul_le_mul (late_step_norm hn hp ha hab hb hu j) (latePath_le hn hp ha j)
    (abs_nonneg _) (by positivity)).trans
  rw [div_mul_cancel₀ _ (by positivity)]

theorem Mature.late_self (h : Mature p n) (hp : Allowed p) (ht : t < n) (j : Fin (dim n)) :
    -15 ≤ (lateClock p n t j - lateClock p n (t+1) j) * lateClock p n (t+1) j := by
  obtain ⟨hl, hu⟩ := min_time n t (M n)
  rcases hl.eq_or_lt with he | he
  · rw [lateClock, lateClock, he]
    norm_num
  have ha : (1:ℝ) < min (r n (t+1)) (M n) := by
    have hr := pad_le_time ht
    have hp' : 1 < (pad n:ℝ) := by exact_mod_cast h.padding
    have hh : r n (t+1) < M n := by
      by_contra! hh
      rw [min_eq_right hh] at he
      exact not_lt_of_ge (min_le_right _ _) he
    exact lt_min (hp'.trans_le hr) ((hp'.trans_le hr).trans hh)
  have hh := late_step_bound h.horizon hp.toBounded ha he (min_le_right _ _) hu j
  rw [lateClock, lateClock, ← mul_sub, mul_mul_mul_comm, Real.mul_self_sqrt hp.sigma.1]
  have hv := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hh) hp.sigma.1
  linarith only [hv, hp.sigma.2]

theorem Mature.χ_one (h : Mature p n) (ht : t ≤ n) (hr : r n t ≤ M n) : χ n t = 1 := by
  have hr' := zero_lt_one.trans_le (r_ge h.pos ht)
  have hm : 0 < stages n := by have := h.many; omega
  have hM : (stages n:ℝ)^(700*stages n) * M n ≤ M₀ n := by
    exact_mod_cast Nat.mul_div_le (M₀ n) (stages n^(700*stages n))
  have hl := Real.log_le_log (by positivity : 0 < (stages n:ℝ)^(700*stages n))
    ((le_div_iff₀ hr').mpr ((mul_le_mul_of_nonneg_left hr (by positivity)).trans hM))
  rw [Real.log_pow] at hl
  push_cast at hl
  have he : 7 * stages n * B n ≤ ξ n t := by
    apply le_trans _ (le_max_left _ _)
    unfold B width
    linarith only [hl]
  apply min_eq_left
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀ (zero_lt_one.trans_le h.stretch)]
  linarith only [he, h.stretch]

theorem Mature.χ_bound (h : Mature p n) (ht : t < n) (i : Fin (count n)) :
    |χ n t - χ n (t+1)| ≤ 2 / freqScale n i := by
  have hr := r_ge h.pos ht
  have hr' := zero_lt_one.trans_le hr
  have hk := freq_pos i
  rcases le_total (r n t) (M n:ℝ) with he | he
  · have hs : r n (t+1) ≤ M n := by linarith only [he, r_step n t]
    rw [h.χ_one ht.le he, h.χ_one ht hs, sub_self, abs_zero]
    positivity
  have hv : freqScale n i ≤ 2 * r n (t+1) := by
    linarith only [freq_le h.padding i, he, r_step n t, hr]
  have hM := M₀_pos h.pos h.many
  have hr0 := zero_lt_one.trans_le (r_ge h.pos ht.le)
  have h1 := log_step hr' (show r n (t+1) ≤ r n t by linarith only [r_step n t])
    (r_step n t).le
  unfold χ
  apply (clip_lip _ _).trans
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos (zero_lt_one.trans_le h.stretch)]
  apply (div_le_self (abs_nonneg _) h.stretch).trans
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [Real.log_div (by positivity) hr0.ne', Real.log_div (by positivity) hr'.ne',
    sub_sub_sub_cancel_left, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (Real.log_le_log hr' (by linarith only [r_step n t])))]
  apply le_trans (b := 1 / r n (t+1))
  · rw [le_div_iff₀ hr', mul_comm]
    exact h1
  rw [div_le_div_iff₀ hr' hk]
  linarith only [hv]

theorem Mature.plane_product (h : Mature p n) (hp : Allowed p) (ht : t < n)
    {s : ℕ} (hs : s ≤ n) (i : Fin (count n)) (b : Bool) :
    |(plane p n t i b - plane p n (t+1) i b) * plane p n s i b| ≤ 4 := by
  let k := freqScale n i
  have hk : 0 < k := freq_pos _
  have hdiff : |r n t/k - r n (t+1)/k| = 1/k := by
    rw [← sub_div, r_step n t, add_sub_cancel_left, abs_of_pos (by positivity)]
  have he : |angle p n t i - angle p n (t+1) i| ≤ 1/k := by
    rw [angle, angle, mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg hp.omega]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp.frequency).trans hdiff.le
  let f (x : ℝ) := if b then sin x else cos x
  have hf (x : ℝ) : |f x| ≤ 1 := by
    unfold f
    split
    · exact abs_sin_le_one _
    · exact abs_cos_le_one _
  have hf' : |f (angle p n t i) - f (angle p n (t+1) i)| ≤ 1/k := by
    unfold f
    split
    · exact (abs_sin_sub_sin_le _ _).trans he
    · exact (abs_cos_sub_cos_le _ _).trans he
  have hr := radial_bounds hp.toValid (div_nonneg (zero_le_one.trans (r_ge h.pos ht)) hk.le)
  have hc : χ n t ∈ Set.Icc (0:ℝ) 1 := clip_range _
  have hv : |radiusFactor p n t i - radiusFactor p n (t+1) i| ≤ 3/k := by
    apply (product_change (show |χ n t| ≤ 1 by rw [abs_of_nonneg hc.1]; exact hc.2)
      (show |radial p (r n (t+1)/k)| ≤ 1 by
        rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hr.1)]
        exact hr.2)
      ((radial_lip hp.toValid _ _).trans hdiff.le) (h.χ_bound ht i)).trans
    unfold k
    exact le_of_eq (by ring)
  let g (s : ℕ) := radiusFactor p n s i * f (angle p n s i)
  have hg : |g t - g (t+1)| ≤ 4/k :=
    (product_change (h.radius_abs hp ht.le i) (hf _) hf' hv).trans (le_of_eq (by ring))
  have hg' : |g s| ≤ 1 := by
    unfold g
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (h.radius_abs hp hs i)
  let a := √p.σ * √(k * scaleWeight n i)
  have hw : 0 < scaleWeight n i ∧ scaleWeight n i ≤ 1 := weight_bounds h.horizon _
  have ha : a^2 ≤ k := by
    unfold a
    rw [mul_pow, Real.sq_sqrt hp.sigma.1,
      Real.sq_sqrt (mul_nonneg hk.le hw.1.le)]
    exact (mul_le_of_le_one_left (mul_nonneg hk.le hw.1.le) hp.sigma.2).trans
      (mul_le_of_le_one_right hk.le hw.2)
  have hb : |a^2 * ((g t - g (t+1)) * g s)| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
    apply (mul_le_mul ha ((mul_le_of_le_one_right (abs_nonneg _) hg').trans hg)
      (by positivity) hk.le).trans
    rw [mul_div_cancel₀ _ hk.ne']
  change |(a * radiusFactor p n t i * f (angle p n t i) -
    a * radiusFactor p n (t+1) i * f (angle p n (t+1) i)) *
    (a * radiusFactor p n s i * f (angle p n s i))| ≤ 4
  unfold g at hb
  convert hb using 2
  ring

theorem Mature.plane_self (h : Mature p n) (hp : Allowed p) (ht : t < n)
    (i : Fin (count n)) (b : Bool) :
    -4 ≤ (plane p n t i b - plane p n (t+1) i b) * plane p n (t+1) i b := by
  exact (abs_le.mp (h.plane_product hp ht ht i b)).1

end LastIterate.Lower.Construction
