module

public import LastIterate.Lower.WaveChange

/-!
# The scalar coordinate in the comparison with the origin

The accelerated decrement occurs only on a short terminal interval. Counting
the accelerated steps gives a uniform lower bound on the remaining scalar.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t : ℕ}

theorem time_count (hn : 0 < n) (ht : t ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    (((range t).filter (fun j ↦ r n (j+1) ≤ c)).card:ℝ) ≤ c := by
  have hh : n < N n := Nat.lt_add_of_pos_right (pad_pos hn)
  apply le_trans _ (Nat.floor_le hc)
  apply Nat.cast_le.mpr
  apply le_trans _ (le_of_eq (card_range ⌊c⌋₊))
  apply card_le_card_of_injOn (fun j ↦ N n - (j+1) - 1)
  · intro j hj
    obtain ⟨hj', he⟩ := mem_filter.mp hj
    have hj'' := mem_range.mp hj'
    have hm : N n - (j+1) ≤ ⌊c⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub (by omega)]
      exact he
    apply mem_range.mpr
    dsimp
    omega
  · intro i hi j hj hij
    have h1 := mem_range.mp (mem_filter.mp hi).1
    have h2 := mem_range.mp (mem_filter.mp hj).1
    dsimp at hij
    omega

noncomputable def threshold (n : ℕ) := (M₀ n:ℝ) / (stages n:ℝ)^100

theorem scalar_lower (hn : 0 < n) (hm : 2 ≤ stages n) (ht : t ≤ n) :
    8 * √(N n) ≤ scalar n t := by
  have hm' : (1:ℝ) ≤ stages n := by exact_mod_cast (show 1 ≤ stages n by omega)
  have hm0 := zero_lt_one.trans_le hm'
  have hN : 0 < N n := hn.trans_le (Nat.le_add_right _ _)
  have hc : 0 ≤ threshold n := by unfold threshold; positivity
  have hh := time_count hn ht hc
  have hu := (mul_le_mul hh (pow_le_pow_right₀ hm' (by decide : 4 ≤ 100))
    (by positivity) hc).trans (show threshold n * (stages n:ℝ)^100 ≤ N n by
      rw [threshold, div_mul_cancel₀ _ (by positivity)]
      exact_mod_cast M₀_le n)
  have ht' : (t:ℝ) ≤ N n := by exact_mod_cast ht.trans (Nat.le_add_right _ _)
  have he : (∑ j ∈ range t, decrement n (j+1)) ≤ 2 * √(N n) := by
    unfold decrement
    rw [← sum_div, sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range, nsmul_eq_mul,
      nsmul_eq_mul, div_le_iff₀ (by positivity), mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    unfold threshold at hu
    linarith only [hu, ht']
  unfold scalar
  linarith only [he]

theorem scalar_step (n t : ℕ) : scalar n t - scalar n (t+1) = decrement n (t+1) := by
  rw [scalar, scalar, sum_range_succ]
  ring

theorem scalar_self (hn : 0 < n) (hm : 2 ≤ stages n) (ht : t < n) :
    8 * (1 + if r n (t+1) ≤ threshold n then (stages n:ℝ)^4 else 0) ≤
      (scalar n t - scalar n (t+1)) * scalar n (t+1) := by
  have hN : 0 < N n := hn.trans_le (Nat.le_add_right _ _)
  rw [scalar_step, decrement, threshold]
  apply le_trans _ (mul_le_mul_of_nonneg_left (scalar_lower hn hm ht)
    (by split <;> positivity))
  exact le_of_eq (by field_simp)

theorem early_time (hn : 0 < n) (hm : 2 ≤ stages n) (ht : t ≤ n)
    (h : ¬ r n t ≤ threshold n) : ξ n t ≤ B n := by
  have hM := M₀_pos hn hm
  have hr := zero_lt_one.trans_le (r_ge hn ht)
  have hm' : 0 < stages n := by omega
  have hu := (div_lt_iff₀ (by positivity : 0 < (stages n:ℝ)^100)).mp (lt_of_not_ge h)
  rw [mul_comm] at hu
  have hh := Real.log_le_log (by positivity) ((div_lt_iff₀ hr).mpr hu).le
  rw [Real.log_pow, Nat.cast_ofNat] at hh
  exact max_le hh (B_pos hm).le

/-- A single horizon threshold for the estimates in the comparison with zero. -/
structure Mature (p : Params) (n : ℕ) : Prop extends Large p n where
  big : 1000000000000 ≤ (stages n:ℝ)
  wide : 400 ≤ B n
  ratio : 10000 * B n ^ 2 ≤ stages n

theorem eventually_mature (hp : Valid p) : ∀ᶠ n : ℕ in atTop, Mature p n := by
  have ho := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).def
    (show (0:ℝ) < 1/10000 by norm_num)
  filter_upwards [eventually_large hp, m_tendsto.eventually (eventually_ge_atTop 1000000000000),
    B_tendsto.eventually (eventually_ge_atTop 400), m_tendsto.eventually ho] with n h hm hb he
  refine ⟨h, hm, hb, ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg _),
    Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] at he
  have hl : 100 * B n ≤ √(stages n:ℝ) := by unfold B width; linarith only [he]
  have hp' := B_pos h.many
  have hh := pow_le_pow_left₀ (by positivity) hl 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  linarith only [hh]

theorem Mature.pos (h : Mature p n) : 0 < n := lt_of_lt_of_le (by decide) h.horizon

theorem Mature.log_big (h : Mature p n) : 100 ≤ L n := by
  linarith only [log_lower h.pos h.many, h.stretch]

theorem Mature.log_small (h : Mature p n) : L n ≤ 1000 * (stages n:ℝ)^2 := by
  linarith only [log_upper h.pos h.many,
    mul_le_mul_of_nonneg_left h.B_le (Nat.cast_nonneg (α := ℝ) (stages n))]

end LastIterate.Lower.Construction
