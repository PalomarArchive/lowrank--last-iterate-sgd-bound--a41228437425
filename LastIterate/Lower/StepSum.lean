module

public import LastIterate.Lower.OneScale

/-!
# Summing the finite-step errors over all dyadic scales
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t s : ℕ}

theorem Mature.pad_growth (h : Mature p n) : 10000 * L n ^ 2 ≤ (n:ℝ)^((3:ℝ)/5) := by
  have hn := h.pos
  have hl : 10000000 ≤ L n := by
    linarith only [log_lower h.pos h.many,mul_le_mul_of_nonneg_left h.wide
      (Nat.cast_nonneg (α := ℝ) (stages n)),h.big]
  have hN : 0 < N n := hn.trans_le (Nat.le_add_right n (pad n))
  have hu : (N n:ℝ) ≤ 2 * n := by
    exact_mod_cast (show N n ≤ 2*n by unfold N; have := pad_le hn; omega)
  have he := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by norm_num) (by positivity)] at he
  change L n ≤ _ at he
  have hd : L n/2 ≤ log n * (3/5) := by
    linarith only [hl,he,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Real.rpow_def_of_pos (by positivity)]
  apply le_trans _ (Real.exp_le_exp.mpr hd)
  have hh := Real.pow_div_factorial_le_exp (L n/2) (by linarith only [hl]) 3
  norm_num [Nat.factorial] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hl (sq_nonneg (L n)),sq_nonneg (L n)]

theorem Mature.scale_sq (h : Mature p n) (i : Fin (count n)) :
    39 * N n * L n^2 ≤ freqScale n i ^ 2 := by
  have hn := h.pos
  have hp : (1:ℝ) ≤ pad n := by exact_mod_cast pad_pos hn
  have hx : (n:ℝ)^((4:ℝ)/5) ≤ 4 * freqScale n i := by
    have hh : (n:ℝ)^((4:ℝ)/5) < (pad n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hp,hh,freq_lower i]
  have hs := pow_le_pow_left₀ (by positivity) hx 2
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), show (4:ℝ)/5*(2:ℕ) = 1+3/5 by norm_num,
    Real.rpow_add (by positivity), Real.rpow_one] at hs
  have hu : (N n:ℝ) ≤ 2 * n := by
    exact_mod_cast (show N n ≤ 2*n by unfold N; have := pad_le hn; omega)
  linarith only [hs,mul_le_mul_of_nonneg_left h.pad_growth (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (L n)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (L n))]

theorem Mature.step_sum (h : Mature p n) (t s : ℕ) :
    ∑ i, stepCost n t s i ≤ edgeUnit n t s := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hd := clipped_nonneg n t s
  have hh (i : Fin (count n)) (_ : i ∈ univ) :
      stepCost n t s i ≤ clipped n t s / (3 * L n^2) := by
    have hk := freq_pos i
    rw [stepCost,span,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (h.scale_sq i) hd]
  apply (sum_le_sum hh).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (count_le h.horizon)
    (by positivity : 0 ≤ clipped n t s / (3 * L n^2))).trans
  change _ ≤ clipped n t s / L n
  exact le_of_eq (by field_simp)

end LastIterate.Lower.Construction
