module

public import LastIterate.Lower.Changes

/-!
# Variation of the four-width mixtures

The smallest active dyadic scale is at least half the padding. This bounds the
angular and radial changes of every rotation, including the switch-on interval.
We conclude that the fixed floor orders the actual record differences.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter MeasureTheory

variable {p : Params} {n t : ℕ}

theorem freq_pos (i : Fin (count n)) : 0 < freqScale n i := by unfold freqScale; positivity

theorem freq_lower (i : Fin (count n)) : (pad n:ℝ) ≤ 2 * freqScale n i := by
  unfold freqScale
  have hh := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (pad n)).le
  rw [pow_succ'] at hh
  exact_mod_cast hh.trans (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ i.val)))

theorem arg_step (ht : t < n) (i : Fin (count n)) :
    |r n t / freqScale n i - r n (t+1) / freqScale n i| ≤ 2 * step n := by
  have hp := pad_pos (show 0 < n by omega)
  have hk := freq_pos i
  rw [← sub_div, r_step n t, add_sub_cancel_left, abs_div, abs_one, abs_of_pos hk, step,
    ← mul_div_assoc, div_le_div_iff₀ hk (by positivity)]
  linarith only [freq_lower i]

theorem angle_step (hp : Allowed p) (ht : t < n) (i : Fin (count n)) :
    |angle p n t i - angle p n (t+1) i| ≤ 2 * step n := by
  rw [angle, angle, mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg hp.omega]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp.frequency).trans (arg_step ht i)

theorem radial_lip (hp : Valid p) (x y : ℝ) : |radial p x - radial p y| ≤ |x-y| := by
  have hi (u : ℝ) := bump_continuous.intervalIntegrable (μ := volume) u 3
  have hh (u : ℝ) (_ : u ∈ Set.uIoc x y) : ‖bump u‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (bump_nonneg _)]
    exact bump_le _
  have he := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [Real.norm_eq_abs, one_mul, abs_sub_comm y x] at he
  rw [radial, radial, sub_sub_sub_cancel_left, ← mul_sub,
    ← intervalIntegral.integral_add_adjacent_intervals
      (bump_continuous.intervalIntegrable x y) (hi y), sub_add_cancel_right, abs_mul,
    abs_of_nonneg hp.small.1, abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hp.small.2] : p.ε ≤ 1)).trans he

theorem Large.radius_abs (h : Large p n) (hp : Allowed p) (ht : t ≤ n)
    (i : Fin (count n)) : |radiusFactor p n t i| ≤ 1 := by
  have hn := h.horizon
  have hr := radial_bounds hp.toValid (div_nonneg
    (zero_le_one.trans (r_ge (by omega) ht)) (freq_pos i).le)
  have hc : χ n t ∈ Set.Icc (0:ℝ) 1 := clip_range _
  rw [radiusFactor, abs_mul, abs_of_nonneg hc.1,
    abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hr.1)]
  exact (mul_le_of_le_one_right hc.1 hr.2).trans hc.2

theorem Large.radius_step (h : Large p n) (hp : Allowed p) (ht : t < n)
    (i : Fin (count n)) : |radiusFactor p n t i - radiusFactor p n (t+1) i| ≤ 3 * step n := by
  have hn := h.horizon
  have hr := radial_bounds hp.toValid (div_nonneg
    (zero_le_one.trans (r_ge (by omega) ht)) (freq_pos i).le)
  have hc : χ n t ∈ Set.Icc (0:ℝ) 1 := clip_range _
  have he := product_change (show |χ n t| ≤ 1 by rw [abs_of_nonneg hc.1]; exact hc.2)
    (show |radial p (r n (t+1) / freqScale n i)| ≤ 1 by
      rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hr.1)]
      exact hr.2)
    ((radial_lip hp.toValid _ _).trans (arg_step ht i)) (h.χ_step ht)
  exact he.trans (le_of_eq (by ring))

theorem Large.trig_step (h : Large p n) (hp : Allowed p) (ht : t < n)
    (i : Fin (count n)) (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hl : ∀ x y, |f x - f y| ≤ |x-y|) :
    |√p.ω * radiusFactor p n t i * f (angle p n t i) -
      √p.ω * radiusFactor p n (t+1) i * f (angle p n (t+1) i)| ≤ 5 * step n := by
  rw [mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (sqrt_le_one.mpr hp.frequency)).trans
  apply (product_change (h.radius_abs hp ht.le i) (hf _) ((hl _ _).trans (angle_step hp ht i))
    (h.radius_step hp ht i)).trans
  exact le_of_eq (by ring)

theorem Large.weight4_step (h : Large p n) (hp : Allowed p) (ht : t < n)
    (i : Fin (count n)) (l : Fin 4) :
    |weight4 p n t i l - weight4 p n (t+1) i l| ≤ 352 * step n := by
  have hw : 0 < scaleWeight n i ∧ scaleWeight n i ≤ 1 := weight_bounds h.horizon _
  have hp' : √p.σ * √(scaleWeight n i) ≤ 1 :=
    (mul_le_of_le_one_right (sqrt_nonneg _) (sqrt_le_one.mpr hw.2)).trans
      (sqrt_le_one.mpr hp.sigma.2)
  have hu : |Wave.u l| ≤ 32 := by fin_cases l <;> norm_num [Wave.u]
  have hv : |Wave.v l| ≤ 32 := by fin_cases l <;> norm_num [Wave.v]
  have hc := h.trig_step hp ht i cos abs_cos_le_one abs_cos_sub_cos_le
  have hs := h.trig_step hp ht i sin abs_sin_le_one abs_sin_sub_sin_le
  rw [weight4, weight4, ← mul_sub, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ √p.σ * √(scaleWeight n i))]
  apply (mul_le_of_le_one_left (abs_nonneg _) hp').trans
  unfold Wave.coeff Wave.weights
  rw [add_sub_add_comm, add_sub_add_comm, ← mul_sub, ← mul_sub, ← mul_sub]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 32)]
  linarith only [mul_le_mul hu hc (abs_nonneg _) (by norm_num),
    mul_le_mul hv hs (abs_nonneg _) (by norm_num), h.lam_step ht]

theorem Large.wave_step (h : Large p n) (hp : Allowed p) (ht : t < n)
    (i : Fin (count n)) (j : ℕ) :
    |waveRecord p n i t j - waveRecord p n i (t+1) j| ≤ 1408 * step n * tail n j := by
  unfold waveRecord
  apply le_trans (sum_change (a := 352 * step n * tail n j) ?_)
  · rw [card_univ, Fintype.card_fin, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  intro l _
  have hm := h.many
  have hs := step_nonneg n
  rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg (fixed_q hm _).1 _)]
  exact mul_le_mul (h.weight4_step hp ht i l) (fixed_tail hm (by omega) j)
    (pow_nonneg (fixed_q hm _).1 _) (by positivity)

theorem Large.rate_change (h : Large p n) (hp : Allowed p) (hB : 400 ≤ B n) :
    ∀ k t, t < n → ∀ j, |signals p n k t j - signals p n k (t+1) j| ≤
      10000 * (stages n:ℝ)^5 * step n * tail n j := by
  intro k t ht j
  have hm := h.many
  have hd := step_nonneg n
  have hq := tail_nonneg hm j
  have h5 := one_le_pow₀ (n := 5) h.one_le
  refine Fin.cases ?_ (fun k' ↦ ?_) k
  · apply (h.main_step hp ht j).trans
    apply mul_le_mul_of_nonneg_right _ hq
    apply mul_le_mul_of_nonneg_right _ hd
    linarith only [h5, pow_le_pow_right₀ h.one_le (by decide : 4 ≤ 5)]
  refine Fin.cases ?_ (fun l ↦ ?_) k'
  · apply (h.slow_step hp hB ht j).trans
    apply mul_le_mul_of_nonneg_right _ hq
    apply mul_le_mul_of_nonneg_right _ hd
    linarith only [h5, pow_le_pow_right₀ h.one_le (by decide : 2 ≤ 5)]
  refine Fin.cases ?_ (fun i ↦ ?_) l
  · apply (h.late_step hp hB ht j).trans
    apply mul_le_mul_of_nonneg_right _ hq
    apply mul_le_mul_of_nonneg_right _ hd
    linarith only [h5, pow_le_pow_right₀ h.one_le (by decide : 2 ≤ 5)]
  apply (h.wave_step hp ht i j).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h5]) hd) hq

theorem Large.slowChange (h : Large p n) (hp : Allowed p) (hB : 400 ≤ B n) :
    SlowChange p n := by
  intro k t ht j
  have hn := h.horizon
  exact (h.rate_change hp hB k t ht j).trans (floor_budget (by omega) h.many j)

theorem eventually_local (hp : Allowed p) : ∀ᶠ n : ℕ in atTop, (data p n).Local n := by
  filter_upwards [eventually_large hp.toValid, B_tendsto.eventually (eventually_ge_atTop 400)]
    with n h hb
  exact local_of_slowChange hp.toValid h.horizon h.many (h.slowChange hp hb)

end LastIterate.Lower.Construction
