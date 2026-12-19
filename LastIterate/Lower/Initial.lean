module

public import LastIterate.Lower.Scale

/-!
# Initial radius of the proposed family

The large number of possible histories does not enter the bound. The two shared
paths cost at most seven times the padded horizon each, and all rotating planes
vanish at the initial time.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {n : ℕ} {p : Params}

structure Bounded (p : Params) : Prop extends Valid p where
  gamma : p.γ ∈ Set.Icc (0:ℝ) 1
  rho : p.ρ ∈ Set.Icc (0:ℝ) 1
  sigma : p.σ ∈ Set.Icc (0:ℝ) 1

theorem vertex_bound (n i : ℕ) (j : Fin (dim n)) : |vertex n i j| ≤ 1 := by
  have h : ((4:ℝ)/5)^(j.val-i-1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  unfold vertex
  split_ifs <;> first | norm_num <;> done | skip
  all_goals
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((4:ℝ)/5)^(j.val-i-1))]
    norm_num
    linarith

theorem path_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (j : Fin (dim n)) : |path n x j| ≤ 1 := by
  let y := x - (⌊x⌋₊:ℝ)
  have h0 : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le hx)
  have h1 : 0 ≤ 1-y := by unfold y; linarith [Nat.lt_floor_add_one x]
  unfold path Ramps.mix
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h0]
  linarith only [mul_le_mul_of_nonneg_left (vertex_bound n ⌊x⌋₊ j) h1,
    mul_le_mul_of_nonneg_left (vertex_bound n (⌊x⌋₊+1) j) h0]

theorem smooth_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (j : Fin (dim n)) :
    |smoothPath n x j| ≤ 1 := by
  have h (u : ℝ) (hu : u ∈ Set.uIoc (0:ℝ) 1) : ‖path n (x+u) j‖ ≤ 1 := by
    rw [Set.uIoc_of_le zero_le_one] at hu
    rw [Real.norm_eq_abs]
    exact path_bound n (add_nonneg hx hu.1.le) j
  simpa [smoothPath, Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

theorem M₀_le (n : ℕ) : M₀ n ≤ N n := Nat.div_le_self _ _
theorem M_le (n : ℕ) : M n ≤ N n := (Nat.div_le_self _ _).trans (M₀_le _)

theorem switch_zero (hn : 0 < n) (hm : 2 ≤ stages n) : χ n 0 = 0 := by
  have hN : 0 < N n := hn.trans_le (Nat.le_add_right _ _)
  have hu : (M₀ n:ℝ) ≤ N n := by exact_mod_cast M₀_le n
  have hx : ξ n 0 = 0 := by
    unfold ξ r
    rw [Nat.cast_zero, sub_zero]
    exact max_eq_right (log_nonpos (by positivity) ((div_le_one (by positivity)).mpr hu))
  have hb := B_pos hm
  unfold χ clip
  rw [hx, max_eq_left (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (by positivity)) (by positivity)), min_eq_right zero_le_one]

theorem weight_zero (n : ℕ) : weight n 0 = 1 / L n := by simp [weight]

theorem plane_zero (hn : 0 < n) (hm : 2 ≤ stages n) (i : Fin (count n)) (ax : Bool) :
    plane p n 0 i ax = 0 := by simp [plane, radiusFactor, switch_zero hn hm]

private theorem factor_bound {x u v l : ℝ} (hx : |x| ≤ 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : 0 ≤ v) (hl : 0 < l) : u*v*(1/l)*x^2 ≤ v/l := by
  have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs, one_pow] at hx2
  calc
    _ ≤ u*v*(1/l) := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg hu.1 hv) (by positivity)) hx2
    _ ≤ v*(1/l) := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hv hu.2) (by positivity)
    _ = _ := by ring

theorem early_bound (hn : 3 ≤ n) (hp : Bounded p) (j : Fin (dim n)) :
    earlyClock p n 0 j ^ 2 ≤ N n / L n := by
  have hl := zero_lt_one.trans_le (log_ge hn)
  have hu : (M₀ n:ℝ) ≤ N n := by exact_mod_cast M₀_le n
  have hg := hp.gamma.1
  simp only [earlyClock, r, Nat.cast_zero, sub_zero, min_eq_right hu, mul_pow,
    Real.sq_sqrt (div_nonneg hg hl.le), Real.sq_sqrt (Nat.cast_nonneg _)]
  apply le_trans _ (div_le_div_of_nonneg_right hu hl.le)
  convert factor_bound (path_bound n (log_natCast_nonneg (M₀ n)) j) hp.gamma
    (Nat.cast_nonneg (M₀ n)) hl using 1
  ring

theorem late_bound (hn : 3 ≤ n) (hp : Bounded p) (j : Fin (dim n)) :
    lateClock p n 0 j ^ 2 ≤ N n / L n := by
  have hl := zero_lt_one.trans_le (log_ge hn)
  have hu : (M n:ℝ) ≤ N n := by exact_mod_cast M_le n
  have hw : weight n (log ((M n:ℝ) / M n)) = 1 / L n := by
    by_cases he : (M n:ℝ) = 0
    · simpa [he] using weight_zero n
    · rw [div_self he, Real.log_one, weight_zero]
  have hr := hp.rho.1
  have hs := hp.sigma.1
  simp only [lateClock, r, Nat.cast_zero, sub_zero, min_eq_right hu, latePath, hw, mul_pow,
    Real.sq_sqrt hs, Real.sq_sqrt (by positivity : 0 ≤ p.ρ * M n * (1 / L n))]
  apply le_trans _ (div_le_div_of_nonneg_right hu hl.le)
  apply le_trans (mul_le_of_le_one_left (by positivity) hp.sigma.2)
  exact factor_bound (smooth_bound n (log_natCast_nonneg (M n)) j) hp.rho
    (Nat.cast_nonneg (M n)) hl

theorem clock_bound (hn : 3 ≤ n) (f : Fin (dim n) → ℝ) (hf : ∀ j, f j ^ 2 ≤ N n / L n) :
    ∑ j, f j ^ 2 ≤ 7 * N n := by
  have hl := log_ge hn
  have hd : (dim n:ℝ) ≤ 7 * L n := by
    unfold dim
    push_cast
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hl)]
  have hp := zero_lt_one.trans_le hl
  apply (sum_le_sum (s := univ) (fun i _ ↦ hf i)).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (N n))]

theorem initial_clocks (hn : 3 ≤ n) (hm : 2 ≤ stages n) (hp : Bounded p) :
    ∑ j, (data p n).clock j 0 ^ 2 ≤ 114 * N n := by
  change (∑ j, clocks p n 0 ((Fintype.equivFin (Axis n)).symm j) ^ 2) ≤ _
  rw [(Fintype.equivFin (Axis n)).symm.sum_comp (fun j ↦ clocks p n 0 j ^ 2)]
  simp only [Axis, Fintype.sum_sum_type, clocks, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, plane_zero (p := p) (by omega : 0 < n) hm,
    zero_pow (by decide : 2 ≠ 0), sum_const_zero]
  have he : scalar n 0 ^ 2 = 100 * N n := by
    norm_num [scalar, mul_pow, Real.sq_sqrt]
  rw [he]
  linarith only [clock_bound hn _ (early_bound hn hp), clock_bound hn _ (late_bound hn hp)]

theorem initial_bound (hn : 3 ≤ n) (hm : 2 ≤ stages n) (hp : Bounded p) :
    (data p n).initial n ≤ 236 * n := by
  have hl := zero_lt_one.trans_le (log_ge hn)
  have hu : (data p n).slot n 0 = 1 + 1/64 := by
    change 1 + 1/64/L n * log ((n:ℝ) + pad n - (0:ℕ)) = _
    rw [Nat.cast_zero, sub_zero, ← Nat.cast_add, show log ((n+pad n:ℕ):ℝ) = L n from rfl,
      div_mul_cancel₀ _ hl.ne']
  have hpad : (pad n:ℝ) ≤ n := by exact_mod_cast pad_le (by omega : 0 < n)
  have hc := initial_clocks hn hm hp
  rw [N, Nat.cast_add] at hc
  rw [Blocks.initial, hu, show (data p n).pad = pad n from rfl]
  linarith only [hc, hpad, Nat.cast_nonneg (α := ℝ) n]

end LastIterate.Lower.Construction
