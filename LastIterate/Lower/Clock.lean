module

public import LastIterate.Lower.Late

/-!
# The combined clock self product

The later clocks are constant while the scalar coordinate has its small decrement.
After the switch its larger decrement covers the costs of all the other clocks.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t : ℕ}

theorem clock_eq (p : Params) (n t : ℕ) :
    (data p n).clockCross t t =
      (scalar n t - scalar n (t+1)) * scalar n (t+1) +
      ((∑ j, (earlyClock p n t j - earlyClock p n (t+1) j) * earlyClock p n (t+1) j) +
      ((∑ j, (lateClock p n t j - lateClock p n (t+1) j) * lateClock p n (t+1) j) +
      ∑ a : Fin (count n) × Bool, (plane p n t a.1 a.2 - plane p n (t+1) a.1 a.2) *
        plane p n (t+1) a.1 a.2)) := by
  simp only [Blocks.clockCross, data]
  rw [(Fintype.equivFin (Axis n)).symm.sum_comp (fun j ↦
    (clocks p n t j - clocks p n (t+1) j) * clocks p n (t+1) j)]
  simp only [Axis, Fintype.sum_sum_type, clocks, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]

theorem Mature.early_off (h : Mature p n) (ht : t ≤ n) (he : ξ n t ≤ B n) :
    lam n t = 0 ∧ χ n t = 0 ∧ (M n:ℝ) ≤ r n t := by
  have hb := B_pos h.many
  have hh := mul_le_mul_of_nonneg_right h.one_le hb.le
  have hx : ξ n t ≤ 3 * stages n * B n := by linarith only [hh, he, hb]
  have hl : lam n t = 0 := by
    unfold lam clip
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)),
      min_eq_right zero_le_one]
  have hc : χ n t = 0 := le_antisymm ((switch_le h.many t).trans hl.le) (clip_range _).1
  exact ⟨hl, hc, by linarith only [late_cutoff h.pos h.many ht hx, Nat.cast_nonneg (α := ℝ) (M n)]⟩

theorem Mature.clock_early (h : Mature p n) (hp : Allowed p) (ht : t < n)
    (hr : ¬r n (t+1) ≤ threshold n) : 7 ≤ (data p n).clockCross t t := by
  have hs := scalar_self h.pos h.many ht
  rw [ite_eq_right hr] at hs
  obtain ⟨_, hc, hM⟩ := h.early_off ht (early_time h.pos h.many ht hr)
  have hM' : (M n:ℝ) ≤ r n t := by linarith only [hM, r_step n t]
  have hl (j : Fin (dim n)) : lateClock p n t j = lateClock p n (t+1) j := by
    rw [lateClock, lateClock, min_eq_right hM, min_eq_right hM']
  have hv (i : Fin (count n)) (b : Bool) : plane p n (t+1) i b = 0 := by
    simp [plane, radiusFactor, hc]
  rw [clock_eq]
  simp only [hl, sub_self, zero_mul, hv, mul_zero, sum_const_zero, add_zero]
  linarith only [hs, h.early_self hp ht]

theorem Mature.clock_late (h : Mature p n) (hp : Allowed p) (ht : t < n)
    (hr : r n (t+1) ≤ threshold n) :
    7 * (stages n:ℝ)^4 ≤ (data p n).clockCross t t := by
  have hs := scalar_self h.pos h.many ht
  rw [ite_eq_left hr] at hs
  have hl := sum_le_sum (s := univ) (fun j _ ↦ h.late_self hp ht j)
  have hw := sum_le_sum (s := univ) (fun a : Fin (count n) × Bool ↦
    fun _ ↦ h.plane_self hp ht a.1 a.2)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat] at hw
  have hd : (dim n:ℝ) ≤ L n + 6 := by
    unfold dim
    push_cast
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans (log_ge h.horizon))]
  rw [clock_eq]
  linarith only [hs, h.early_self hp ht, hl, hw, count_le h.horizon, hd, h.log_small,
    mul_le_mul_of_nonneg_right h.big (sq_nonneg (stages n:ℝ)),
    pow_le_pow_right₀ h.one_le (by decide : 3 ≤ 4), one_le_pow₀ (n := 2) h.one_le]

end LastIterate.Lower.Construction
