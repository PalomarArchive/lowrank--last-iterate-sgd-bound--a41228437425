module

public import LastIterate.Lower.Shape

/-!
# Size of the fast and slow increments

The horizon controls the number of ramps through `stages`. Both relative increments
are eventually small, including at the first large step. All constants are independent
of the horizon.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n : ℕ} {p : Params}

theorem log_lower (hn : 0 < n) (hm : 2 ≤ stages n) :
    100 * stages n * B n ≤ L n := by
  have h : (stages n:ℝ)^(10000*stages n) ≤ N n := by
    exact_mod_cast (stages_lower hn).trans (Nat.le_add_right n (pad n))
  have hm' : 0 < stages n := by omega
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h1
  push_cast at h1
  unfold L B width
  linarith only [h1]

theorem log_upper (hn : 0 < n) (hm : 2 ≤ stages n) :
    L n ≤ 1000 * stages n * B n := by
  let m := stages n
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h1 : (n:ℝ) + 1 ≤ ((m:ℝ) + 1)^(10000*(m+1)) := by
    exact_mod_cast Nat.succ_le_of_lt (stages_upper hm)
  have hN : (N n:ℝ) ≤ (((m:ℝ) + 1)^(10000*(m+1)))^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h1 2)
    have hpad : (pad n:ℝ) ≤ n := by exact_mod_cast pad_le hn
    unfold N
    push_cast
    nlinarith only [hpad, sq_nonneg (n:ℝ)]
  have hN' : 0 < N n := hn.trans_le (Nat.le_add_right _ _)
  have he := Real.log_le_log (by positivity) hN
  rw [Real.log_pow, Real.log_pow] at he
  push_cast at he
  have hlog := Real.log_le_log (by positivity : 0 < (m:ℝ)+1)
    (show (m:ℝ) + 1 ≤ (m:ℝ)^2 by nlinarith only [hm'])
  rw [Real.log_pow] at hlog
  push_cast at hlog
  change log (N n) ≤ 1000 * (m:ℝ) * (100 * log m)
  linarith only [he, mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (m:ℝ)+1),
    mul_le_mul_of_nonneg_right hm' (log_natCast_nonneg m), log_natCast_nonneg m]

theorem width_small {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * B n ≤ stages n := by
  have hm : Tendsto (fun n ↦ (stages n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp stages_tendsto
  have h := Real.isLittleO_log_id_atTop.def (show 0 < 1/(100*C) by positivity)
  filter_upwards [hm.eventually h] with n hn
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hn
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hn
  unfold B width
  linarith only [hn]

structure Small (p : Params) (n : ℕ) : Prop where
  slow0 : 0 ≤ slow p n
  fast0 : 0 ≤ fast p n
  first : 10 * slow p n ≤ 1
  switch : 10 * fast p n ≤ 1 + 4 * stages n * slow p n

theorem eventually_small (hp : Valid p) : ∀ᶠ n : ℕ in atTop, Small p n := by
  have h₀ := hp.early
  have h₁ := hp.late
  filter_upwards [eventually_ge_atTop 3, stages_tendsto.eventually (eventually_ge_atTop 2),
    width_small (C := p.ζ₀^2) (by positivity),
    width_small (C := 100000 * p.ζ^2 / p.ζ₀^2) (by positivity)] with n hn hm hu hv
  have hB := B_pos hm
  have hN : 0 < n := by omega
  have hL : 0 < L n := zero_lt_one.trans_le (log_ge hn)
  have hl := log_lower hN hm
  have hh := log_upper hN hm
  refine ⟨by unfold slow; positivity, by unfold fast; positivity, ?_, ?_⟩
  · rw [slow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    apply Real.le_sqrt_of_sq_le
    linarith only [hl, mul_le_mul_of_nonneg_right hu hB.le]
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hv
    have h2 : 10 * p.ζ * √(L n) ≤ (stages n:ℝ) * p.ζ₀ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt hL.le]
      linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg p.ζ),
        mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) (stages n))]
    unfold fast slow
    rw [← mul_div_assoc]
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h2 hB.le,
      show 0 ≤ (stages n:ℝ) * p.ζ₀ * B n by positivity]

theorem amp_before (p : Params) {i : ℕ} (hi : i ≤ 4 * stages n) :
    amp p n i = 1 + i * slow p n := by
  simp [amp, min_eq_left hi, Nat.sub_eq_zero_of_le hi]

theorem amp_after (p : Params) (n j : ℕ) :
    amp p n (4 * stages n + j) =
      1 + 4 * stages n * slow p n + j * fast p n := by
  rw [amp, min_eq_right (by omega), Nat.add_sub_cancel_left]
  push_cast
  rfl

theorem Small.admissible (h : Small p n) : Ramps.Admissible (amp p n) := by
  intro i
  rcases lt_or_ge i (4 * stages n) with hi | hi
  · have hstep : Ramps.inc (amp p n) i = slow p n := by
      rw [Ramps.inc, amp_before _ hi, amp_before _ hi.le]
      push_cast
      ring
    rw [hstep, amp_before _ hi.le]
    exact ⟨h.slow0, h.first.trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) h.slow0))⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hstep : Ramps.inc (amp p n) (4 * stages n + j) = fast p n := by
      rw [Ramps.inc, Nat.add_assoc, amp_after, amp_after]
      push_cast
      ring
    rw [hstep, amp_after]
    exact ⟨h.fast0, h.switch.trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) h.fast0))⟩

theorem Small.fast_lower (h : Small p n) (i : ℕ) :
    ((i:ℝ)+1) * (p.ζ * width (stages n)) ≤ amp p n (4*stages n+i) := by
  rw [amp_after]
  change ((i:ℝ)+1) * fast p n ≤ _
  linarith only [h.switch, h.fast0]

theorem Small.total_gain (h : Small p n) :
    (stages n:ℝ)^3 * (fast p n)^2 / 12 ≤ Ramps.value (amp p n) (5 * stages n) := by
  have he := ramp_growth (ψ := fun i ↦ Ramps.value (amp p n) (4*stages n+i))
    (m := stages n) (h.admissible.value_nonneg _)
    (h.admissible.fast_steps h.fast0 (fun i _ ↦ h.fast_lower i))
  rwa [show 5 * stages n = 4 * stages n + stages n by omega]

end LastIterate.Lower.Construction
