module

public import LastIterate.Lower.Charges

/-!
# Uniform nonnegativity and the terminal height

The first group of ramps covers all later deductions. In particular no lower bound
on the final height or the loss is required as a hypothesis about the construction.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t : ℕ} {p : Params}

theorem z_nonneg (n t : ℕ) : 0 ≤ z n t :=
  sum_nonneg (fun _ _ ↦ (clip_range _).1)

theorem z_first (hm : 2 ≤ stages n) (h : 3 * stages n * B n ≤ ξ n t) :
    (stages n:ℝ) ≤ z n t := by
  have hB := B_pos hm
  let f (j : ℕ) := clip ((ξ n t - stages n * B n / 2 - 2 * j * B n) / B n)
  have he (j : ℕ) (hj : j ∈ range (stages n)) : f j = 1 := by
    apply min_eq_left
    apply le_trans _ (le_max_right _ _)
    rw [le_div_iff₀ hB]
    have hj' : (j:ℝ) + 1 ≤ stages n := by
      exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
    linarith only [h, hB, mul_le_mul_of_nonneg_right hj' hB.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (stages n)) hB.le]
  have hh := sum_le_sum_of_subset_of_nonneg (f := f)
    (range_mono (show stages n ≤ 5 * stages n by omega)) (fun _ _ _ ↦ (clip_range _).1)
  rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul, mul_one] at hh
  exact hh

theorem Small.ψ_lower (h : Small p n) {i : ℕ} (hi : (i:ℝ) ≤ z n t) :
    Ramps.value (amp p n) i ≤ ψ p n t := by
  have hx : z n t - ⌊z n t⌋₊ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (z_nonneg n t)), by linarith [Nat.lt_floor_add_one (z n t)]⟩
  have h1 := Nat.le_floor hi
  have h2 := hx.1
  have h3 := sub_nonneg.mpr hx.2
  unfold ψ Ramps.height
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact Ramps.mix_ge hx (h.admissible.value_mono h1)
    (h.admissible.value_mono (Nat.le_succ_of_le h1))

theorem Small.slow_gain (h : Small p n) :
    (stages n:ℝ)^3 * slow p n ^ 2 / 12 ≤ Ramps.value (amp p n) (stages n) := by
  refine ramp_growth (h.admissible.value_nonneg _) ?_
  intro i hi
  have hd : ((i:ℝ)+1) * slow p n ≤ amp p n i := by
    rw [amp_before _ (by omega)]
    linarith only [h.first]
  have hs := h.slow0
  have hl := pow_le_pow_left₀ (by positivity) hd 2
  rw [mul_pow] at hl
  linarith only [hl, h.admissible.step i]

/-- Ranges of the fixed constants used for the elementary estimates. -/
structure Allowed (p : Params) : Prop extends Bounded p where
  eta : p.η ∈ Set.Icc (0:ℝ) 1
  slow_le : p.ζ₀ ≤ 1
  fast_le : p.ζ ≤ 1
  omega : 0 ≤ p.ω

theorem m_tendsto : Tendsto (fun n ↦ (stages n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp stages_tendsto

theorem B_tendsto : Tendsto B atTop atTop :=
  (Real.tendsto_log_atTop.comp m_tendsto).const_mul_atTop (by norm_num : (0:ℝ) < 100)

theorem pad_tendsto : Tendsto pad atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 4/5)).comp
    tendsto_natCast_atTop_atTop)

theorem B_sq_small : ∀ᶠ n : ℕ in atTop, B n^2 ≤ stages n := by
  have ho := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).def
    (show (0:ℝ) < 1/100 by norm_num)
  filter_upwards [m_tendsto.eventually ho, stages_tendsto.eventually (eventually_ge_atTop 2)]
    with n h hm
  rw [Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg _),
    Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hl : B n ≤ √(stages n:ℝ) := by unfold B width; linarith only [h]
  simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using pow_le_pow_left₀ (B_pos hm).le hl 2

structure Large (p : Params) (n : ℕ) : Prop extends Small p n where
  horizon : 3 ≤ n
  many : 2 ≤ stages n
  padding : 1 < pad n
  width_le : B n ^ 2 ≤ stages n
  width_ge : 1 ≤ B n
  K_le : p.K ≤ B n^2 / 4
  gain : 312000000000 ≤ stages n * p.ζ₀^2

theorem eventually_large (hp : Valid p) : ∀ᶠ n : ℕ in atTop, Large p n := by
  have he := hp.early
  filter_upwards [eventually_small hp, eventually_ge_atTop 3,
    stages_tendsto.eventually (eventually_ge_atTop 2),
    pad_tendsto.eventually (eventually_gt_atTop 1), B_sq_small,
    B_tendsto.eventually (eventually_ge_atTop 1),
    B_tendsto.eventually (eventually_ge_atTop (4*p.K)),
    m_tendsto.eventually (eventually_ge_atTop (312000000000 / p.ζ₀^2))]
    with n hs hn hm hpad hw hb hk hg
  refine ⟨hs, hn, hm, hpad, hw, hb, ?_, (div_le_iff₀ (by positivity)).mp hg⟩
  nlinarith only [hb, hk]

theorem Large.covers (h : Large p n) (ht : 3 * stages n * B n ≤ ξ n t) :
    26000 * L n ≤ ψ p n t := by
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hn := h.horizon
  have hh := pow_le_pow_left₀ hl.le (log_upper (by omega) h.many) 2
  have hg := mul_le_mul_of_nonneg_right h.gain
    (by positivity : 0 ≤ (stages n:ℝ)^2 * B n^2)
  apply le_trans _ (h.ψ_lower (z_first h.many ht))
  apply le_trans _ h.slow_gain
  rw [slow, div_pow, Real.sq_sqrt hl.le, ← mul_div_assoc, ← div_mul_eq_div_div,
    le_div_iff₀ (by positivity)]
  linarith only [hh, hg]

theorem Large.ψ_nonneg (h : Large p n) (t : ℕ) : 0 ≤ ψ p n t :=
  (h.admissible.value_nonneg 0).trans (h.ψ_lower (by simpa using z_nonneg n t))

theorem Large.height (h : Large p n) (hp : Allowed p) (ht : t ≤ n) :
    ψ p n t ≤ 2 * (data p n).height n t := by
  have hn := h.horizon
  have hr := r_ge (by omega) ht
  have hl := log_ge hn
  have hg := hp.gamma.1
  have hb := sub_nonneg.mpr h.K_le
  have hx : 0 ≤ ξ n t := le_max_right _ _
  have hh : ψ p n t ≤ earlyHeight p n t := by
    have hr' := zero_le_one.trans hr
    unfold earlyHeight
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg
      (div_nonneg hg (zero_le_one.trans hl)) hb) hx)).trans (le_add_of_nonneg_right (by positivity))
  have hleft : (data p n).left n t = r n t := by
    simp only [Blocks.left, data, r, N, Nat.cast_add]
  have hu : 0 ≤ 2 * (data p n).k ^ 2 * log (r n t) :=
    mul_nonneg (by positivity) (Real.log_nonneg hr)
  rw [Blocks.height, hleft, show (data p n).base t = base p n t from rfl, base]
  rcases le_total (ξ n t) (3 * stages n * B n) with he | he
  · rw [early_zero (by omega) h.many ht h.padding he]
    linarith only [hh, hu, h.ψ_nonneg t]
  · linarith only [hh, hu, h.covers he,
      total_lower hn h.many hp.toBounded hp.eta h.width_le ht h.padding]

theorem Large.positive (h : Large p n) (hp : Allowed p) (ht : t ≤ n) :
    0 ≤ (data p n).height n t := by
  linarith only [h.ψ_nonneg t, h.height hp ht]

theorem Large.finish (h : Large p n) (hp : Allowed p) :
    Ramps.value (amp p n) (5 * stages n) ≤ 2 * (data p n).height n n := by
  have hn := h.horizon
  rw [← ψ_final (by omega) h.many]
  exact h.height hp le_rfl

/-- For each fixed admissible choice of constants the constructed height itself
already has the desired asymptotic order at the final step. -/
theorem terminal_height (hp : Allowed p) :
    ∀ᶠ n : ℕ in atTop, p.ζ^2 * polylog n / (24 * 10^11) ≤ (data p n).height n n := by
  filter_upwards [eventually_large hp.toValid] with n h
  have hn : 0 < n := lt_of_lt_of_le (by decide) h.horizon
  have hh := mul_le_mul_of_nonneg_left (polylog_le_stages hn h.many) (sq_nonneg p.ζ)
  have he := final_gain hn h.many h.toSmall
  unfold B at he
  linarith only [hh, he, h.height hp le_rfl]

end LastIterate.Lower.Construction
