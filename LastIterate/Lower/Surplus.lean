module

public import LastIterate.Lower.RampCost

/-!
# Surplus during the increase of the rotation amplitudes

The endpoints of the clipped amplitude interval locate whole ramps even
when one of the original times is far outside that interval.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {n t s : ℕ} {p : Params}

noncomputable def travel (n t s : ℕ) :=
  stages n * B n * (lam n (s+1) - lam n (t+1))

theorem lam_range (n t : ℕ) : lam n t ∈ Set.Icc (0:ℝ) 1 := clip_range _

theorem Mature.travel_bound (h : Mature p n) (t s : ℕ) :
    |travel n t s| ≤ |ξ n (s+1) - ξ n (t+1)| := by
  have hv := zero_lt_one.trans_le h.stretch
  rw [travel, abs_mul, abs_of_pos hv, lam, lam]
  apply (mul_le_mul_of_nonneg_left (clip_lip _ _) hv.le).trans
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hv, mul_div_cancel₀ _ hv.ne']

theorem Mature.phase_upper (h : Mature p n) (hl : lam n t < 1) :
    phase n t ≤ 5/2 * stages n + stages n * lam n t := by
  have hb := B_pos h.many
  have he : (ξ n t - 3 * stages n * B n) / (stages n * B n) ≤ lam n t := by
    unfold lam clip at hl ⊢
    rw [min_eq_right (lt_of_not_ge (fun he ↦ hl.not_ge (le_min le_rfl he))).le]
    exact le_max_right _ _
  rw [phase,div_le_iff₀ hb]
  linarith only [(div_le_iff₀ (zero_lt_one.trans_le h.stretch)).mp he]

theorem Mature.phase_lower (h : Mature p n) (hl : 0 < lam n t) :
    5/2 * stages n + stages n * lam n t ≤ phase n t := by
  have hb := B_pos h.many
  have he : lam n t ≤ (ξ n t - 3 * stages n * B n) / (stages n * B n) := by
    unfold lam clip at hl ⊢
    apply (min_le_right _ _).trans
    exact max_le (le_of_not_gt fun he ↦ hl.not_ge ((min_le_right _ _).trans
      (max_le le_rfl he.le))) le_rfl
  rw [phase,le_div_iff₀ hb]
  linarith only [(le_div_iff₀ (zero_lt_one.trans_le h.stretch)).mp he]

theorem Mature.whole_ramps (h : Mature p n) (hd : 12 * B n ≤ travel n t s) :
    ∃ k, stages n ≤ k ∧ ⌊z n (t+1)⌋₊ + 1 ≤ k ∧ k + 3 ≤ ⌊z n (s+1)⌋₊ := by
  have hb := B_pos h.many
  have hh : 12 ≤ stages n * (lam n (s+1) - lam n (t+1)) :=
    le_of_mul_le_mul_right (by unfold travel at hd; linarith only [hd]) hb
  have ht := lam_range n (t+1)
  have hs := lam_range n (s+1)
  have he : lam n (t+1) < lam n (s+1) := by
    by_contra! he
    linarith only [hh,mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (α := ℝ) (stages n)) (sub_nonpos.mpr he)]
  let u := 5/2 * (stages n:ℝ) + stages n * lam n (t+1)
  have hu : 5/2 * (stages n:ℝ) ≤ u := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) ht.1)
  have hv : u ≤ 7/2 * (stages n:ℝ) := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg (α := ℝ) (stages n))]
  let k := ⌈u/2⌉₊
  have h0 := (show 0 ≤ 5/2 * (stages n:ℝ) by positivity).trans hu
  have h1 : u/2 ≤ (k:ℝ) := Nat.le_ceil _
  have h2 : (k:ℝ) < u/2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : k+4 ≤ 5*stages n := by
    have : (k:ℝ)+4 ≤ 5 * stages n := by linarith only [h2,hv,h.big]
    exact_mod_cast this
  have hm : stages n ≤ k := by
    exact_mod_cast (show (stages n:ℝ) ≤ k by linarith only [h1,hu,h0,h.big])
  have hu' := h.phase_upper (he.trans_le hs.2)
  have hv' := h.phase_lower (ht.1.trans_lt he)
  have hl : phase n (t+1) ≤ 2*k := by change phase n (t+1) ≤ u at hu'; linarith only [h1,hu']
  have hr : 2*((k+4:ℕ):ℝ)-1 ≤ phase n (s+1) := by
    unfold u at h2
    push_cast
    linarith only [hv',hh,h2]
  have hm' := stair_upper (by omega : k ≤ 5 * stages n) hl
  have hn' := stair_lower h3 hr
  rw [← z_eq h.many] at hm' hn'
  have hi := Nat.cast_le.mp ((Nat.floor_le (z_nonneg _ _)).trans hm')
  exact ⟨k+1,by omega,by omega,Nat.le_floor hn'⟩

theorem Mature.main_surplus (h : Mature p n) (hd : 12 * B n ≤ travel n t s) :
    p.ζ₀^2 / 4000000 * L n ≤ mainGap p n t s := by
  obtain ⟨k,hk,hi,hj⟩ := h.whole_ramps hd
  have hx := own_ramp n (t+1)
  have hy := own_ramp n (s+1)
  rw [mainGap_eq hx hy]
  apply le_trans _ (h.admissible.surplus hi hj hx.2 hy.2)
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have hm : stages n * slow p n ≤ amp p n k := by
    apply le_trans _ (h.admissible.mono hk)
    rw [amp_before p (by omega)]
    exact le_add_of_nonneg_left zero_le_one
  have hu := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) h.slow0) hm 2
  apply le_trans _ (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 4))
  rw [slow, mul_pow, div_pow, Real.sq_sqrt hl.le, ← mul_div_assoc, ← div_mul_eq_div_div,
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl.le (log_upper h.pos h.many) 2) (sq_nonneg p.ζ₀)]

end LastIterate.Lower.Construction
