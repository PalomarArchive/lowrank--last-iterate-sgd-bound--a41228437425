module

public import LastIterate.Lower.Initial

/-!
# Location and height of the terminal stage

The integer cutoffs in the construction are retained throughout. At the end of a
full pass, the principal record has traversed all five groups of ramps.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n : ℕ} {p : Params}

theorem terminal_time (n : ℕ) : r n n = pad n := by
  unfold r N
  push_cast
  ring

theorem log_pad (hn : 0 < n) : log (pad n) ≤ 4 / 5 * L n := by
  have hp := pad_pos hn
  have h := Real.log_le_log (by positivity : (0:ℝ) < pad n)
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) ((4:ℝ)/5)))
  rw [Real.log_rpow (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (by exact_mod_cast (Nat.le_add_right n (pad n)))) (by norm_num))

theorem M₀_pos (hn : 0 < n) (hm : 2 ≤ stages n) : 0 < M₀ n := by
  have hm' : 0 < stages n := by omega
  exact Nat.div_pos ((Nat.pow_le_pow_right hm' (show 100*stages n ≤ 10000*stages n by omega)).trans
    ((stages_lower hn).trans (Nat.le_add_right n (pad n)))) (by positivity)

theorem log_M₀ (hn : 0 < n) (hm : 2 ≤ stages n) :
    L n ≤ log (M₀ n) + 2 * stages n * B n := by
  have hm' : 0 < stages n := by omega
  have hM := M₀_pos hn hm
  have hN : 0 < N n := hn.trans_le (Nat.le_add_right n (pad n))
  have hl : (N n:ℝ) ≤ (stages n:ℝ)^(100*stages n) * (2 * M₀ n) := by
    have hh : N n < stages n^(100*stages n) * (M₀ n + 1) :=
      Nat.lt_mul_div_succ _ (by positivity)
    exact_mod_cast hh.le.trans (Nat.mul_le_mul_left _ (show M₀ n + 1 ≤ 2 * M₀ n by omega))
  have he := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num)
    (by positivity), Real.log_pow] at he
  push_cast at he
  have hm2 : 2 ≤ (stages n:ℝ) := by exact_mod_cast hm
  have hh := Real.log_le_log (by norm_num) hm2
  unfold L B width
  linarith only [he, hh, log_natCast_nonneg (stages n),
    mul_le_mul_of_nonneg_right hm2 (log_natCast_nonneg (stages n))]

theorem terminal_ξ (hn : 0 < n) (hm : 2 ≤ stages n) :
    11 * stages n * B n ≤ ξ n n := by
  have hp := pad_pos hn
  have hM := M₀_pos hn hm
  apply le_trans _ (le_max_left _ _)
  rw [terminal_time, Real.log_div (by positivity) (by positivity)]
  linarith only [log_lower hn hm, log_M₀ hn hm, log_pad hn,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (stages n)) (B_pos hm).le]

theorem z_final (hn : 0 < n) (hm : 2 ≤ stages n) :
    z n n = ((5 * stages n : ℕ):ℝ) := by
  have hB := B_pos hm
  have he : ∀ j ∈ range (5 * stages n),
      clip ((ξ n n - stages n * B n / 2 - 2 * j * B n) / B n) = 1 := by
    intro j hj
    apply min_eq_left
    apply le_trans _ (le_max_right _ _)
    rw [le_div_iff₀ hB]
    have hj' : (j:ℝ) + 1 ≤ 5 * stages n := by
      exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
    linarith only [terminal_ξ hn hm, hB, mul_le_mul_of_nonneg_right hj' hB.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (stages n)) hB.le]
  rw [z, sum_congr rfl he, sum_const, card_range, nsmul_eq_mul, mul_one]

theorem ψ_final (hn : 0 < n) (hm : 2 ≤ stages n) :
    ψ p n n = Ramps.value (amp p n) (5 * stages n) := by
  rw [ψ, z_final hn hm, Nat.floor_natCast, sub_self]
  simp [Ramps.height, Ramps.mix]

theorem final_gain (hn : 0 < n) (hm : 2 ≤ stages n) (h : Small p n) :
    (stages n:ℝ)^3 * (p.ζ * B n)^2 / 12 ≤ ψ p n n := by
  rw [ψ_final hn hm]
  exact h.total_gain

end LastIterate.Lower.Construction
