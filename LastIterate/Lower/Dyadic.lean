module

public import LastIterate.Lower.Combine

/-!
# The dyadic scales in the independent construction

The lower cutoff is the largest power of two at most the padding. Indices below
that cutoff repeat the smallest scale. This keeps the index type simple and
preserves the logarithmic bound on the number of terms.
-/

@[expose] public section

namespace LastIterate.Lower.Gaussian

open Real Filter Finset Construction

variable {n m t : ℕ}

abbrev Index (n : ℕ) := Fin (Nat.log 2 (N n) + 1)

noncomputable def scale (n : ℕ) (j : Index n) := 2 ^ max (Nat.log 2 (pad n)) j.val

theorem scale_pos (j : Index n) : 0 < scale n j := by unfold scale; positivity

theorem scale_le (hn : 0 < n) (j : Index n) : scale n j ≤ N n := by
  have hN : 0 < N n := hn.trans_le (Nat.le_add_right _ _)
  apply le_trans _ (Nat.pow_log_le_self 2 hN.ne')
  exact Nat.pow_le_pow_right (by decide) (max_le
    (Nat.log_mono_right (Nat.le_add_left (pad n) n)) (Nat.lt_succ_iff.mp j.isLt))

theorem scale_lower (j : Index n) : pad n ≤ 2 * scale n j := by
  have hh := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (pad n)).le
  rw [pow_succ'] at hh
  exact hh.trans (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))

theorem scale_count (hn : 3 ≤ n) : (Fintype.card (Index n):ℝ) ≤ 3 * L n := by
  have hN : 0 < N n := by unfold N; omega
  have hh : (2:ℝ)^(Nat.log 2 (N n)) ≤ (N n:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hl : (1:ℝ)/2 ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this
    exact this
  have hu := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hu
  change _ ≤ L n at hu
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  linarith only [hu, log_ge hn,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (N n)))]

theorem eventually_scales :
    ∀ᶠ n : ℕ in atTop, ∀ j : Index n, Scale (scale n j) (N n) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ), ht.eventually (eventually_ge_atTop 131072)]
    with n hn he
  intro j
  have hk := scale_pos j
  refine ⟨by exact_mod_cast hk, by exact_mod_cast scale_le hn j, ?_⟩
  have hp : (1:ℝ) ≤ pad n := by exact_mod_cast pad_pos hn
  have hh : (pad n:ℝ) ≤ 2 * scale n j := by exact_mod_cast scale_lower j
  have hx : (n:ℝ)^((4:ℝ)/5) ≤ 4 * scale n j := by
    have hu : (n:ℝ)^((4:ℝ)/5) < (pad n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hp, hh, hu]
  have hs := pow_le_pow_left₀ (by positivity) hx 2
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), show (4:ℝ)/5*(2:ℕ) = 1+3/5 by norm_num,
    Real.rpow_add (by positivity), Real.rpow_one] at hs
  have hu : (N n:ℝ) ≤ 2*n := by
    exact_mod_cast (show N n ≤ 2*n by unfold N; have := pad_le hn; omega)
  rw [div_le_iff₀ (by positivity)]
  change 131072 ≤ (n:ℝ)^((3:ℝ)/5) at he
  linarith only [hs, hu, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]

theorem active (hn : 0 < n) (ht : t < n) :
    ∃ j : Index n, (scale n j:ℝ) ≤ r n (t+1) ∧ r n (t+1)+1 ≤ 2 * scale n j := by
  let u := N n - (t+1)
  have hp : pad n ≤ u := by unfold u N; omega
  have hl := Nat.log_mono_right (b := 2) hp
  have hu := Nat.log_mono_right (b := 2) (show u ≤ N n from Nat.sub_le _ _)
  let j : Index n := ⟨Nat.log 2 u, Nat.lt_succ_of_le hu⟩
  have hk : scale n j = 2^Nat.log 2 u := by unfold scale j; rw [max_eq_right hl]
  have hr : r n (t+1) = u := by
    unfold r u
    rw [Nat.cast_sub (show t+1 ≤ N n by unfold N; omega)]
  refine ⟨j, ?_⟩
  rw [hr, hk]
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  rw [pow_succ'] at he
  exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 ((pad_pos hn).trans_le hp).ne',
    by exact_mod_cast Nat.succ_le_of_lt he⟩

theorem active_margin {k x y : ℝ} (hk : 0 < k) (hx : k ≤ x) (hy : 0 < y) :
    min 1 |log x - log y| / 2 ≤ min 1 (|y-x|/k) := by
  apply le_min (by linarith only [min_le_left (1:ℝ) |log x - log y|])
  rw [le_div_iff₀ hk]
  have hx' := hk.trans_le hx
  have hh : 0 ≤ min 1 |log x - log y| := le_min zero_le_one (abs_nonneg _)
  rcases le_total y x with he | he
  · have hu := mul_le_mul_of_nonneg_left hx hh
    rw [abs_of_nonpos (sub_nonpos.mpr he), abs_of_nonneg
      (sub_nonneg.mpr (Real.log_le_log hy he))]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy he))] at hu
    linarith only [hu, Unused.clipped_log hy he]
  · have hu := mul_le_mul_of_nonneg_left (hx.trans he) hh
    rw [abs_of_nonneg (sub_nonneg.mpr he), abs_sub_comm (log x), abs_of_nonneg
      (sub_nonneg.mpr (Real.log_le_log hx' he))]
    rw [abs_sub_comm (log x), abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx' he))] at hu
    linarith only [hu, Unused.clipped_log hx' he]

end LastIterate.Lower.Gaussian
