module

public import LastIterate.Lower.LossTotal

/-!
# An active dyadic radius for each source in the late interval
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params} {a b k U d : ℝ}

noncomputable def frequency (U : ℝ) := exp (-U) / 4
noncomputable def gainCoeff (U : ℝ) := (frequency U / (2*U))^2 / 8

theorem frequency_pos (U : ℝ) : 0 < frequency U := by unfold frequency; positivity

theorem gainCoeff_pos (hu : 4 ≤ U) : 0 < gainCoeff U := by
  have hh := frequency_pos U
  have hu' : 0 < U := by linarith only [hu]
  unfold gainCoeff
  positivity

theorem frequency_le (hu : 4 ≤ U) : frequency U ≤ 1 := by
  have he := Real.exp_le_one_iff.mpr (by linarith only [hu] : -U ≤ 0)
  unfold frequency
  linarith only [he]

theorem Mature.active_scale (h : Mature p n) (ht : t < n) (hr : r n (t+1) ≤ M n) :
    ∃ i : Fin (count n), freqScale n i ≤ r n (t+1) ∧ r n (t+1) ≤ 2 * freqScale n i := by
  let u := N n - (t+1)
  have he : r n (t+1) = u := by
    unfold r u
    rw [Nat.cast_sub (show t+1 ≤ N n by unfold N; omega)]
  have hp : pad n ≤ u := by unfold u N; omega
  have hu : u ≤ M n := by rw [he] at hr; exact_mod_cast hr
  have hl := Nat.log_mono_right (b := 2) hp
  have hh := Nat.log_mono_right (b := 2) hu
  let i : Fin (count n) := ⟨Nat.log 2 u - Nat.log 2 (pad n),by unfold count; omega⟩
  have hk : freqScale n i = 2^Nat.log 2 u := by
    unfold freqScale i
    rw [Nat.add_sub_of_le hl]
  refine ⟨i,?_⟩
  rw [he,hk]
  have hv := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le
  rw [pow_succ'] at hv
  exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 ((pad_pos h.pos).trans_le hp).ne',
    by exact_mod_cast hv⟩

theorem Mature.y_active (h : Mature p n) (ht : t ≤ n) (he : 0 < y n t) :
    r n t < M n := by
  by_contra! hh
  have ha := h.clock_active ht he
  rw [clockTime,min_eq_right hh] at ha
  exact lt_irrefl _ ha

theorem Mature.scale_dominates (h : Mature p n) (i : Fin (count n))
    (hk : freqScale n i ≤ r n (t+1)) : sourceWeight n t ≤ scaleWeight n i := by
  have hm := zero_lt_one.trans h.M_large
  have hi := freq_pos i
  apply weight_mono h.horizon
  rw [y,Real.log_div hm.ne' (hi.trans_le hk).ne',Real.log_div hm.ne' hi.ne']
  exact max_le (sub_le_sub_left (Real.log_le_log hi hk) _)
    (sub_nonneg.mpr (Real.log_le_log hi (freq_le h.padding i)))

theorem clipped_lower (hu : 4 ≤ U) (hd : 0 ≤ d) (he : d ≤ U) : d/U ≤ min 1 d := by
  have hu' : 0 < U := by linarith only [hu]
  exact le_min ((div_le_one hu').mpr he) (div_le_self hd (by linarith only [hu]))

theorem swing_range (hu : 4 ≤ U) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) (hl : k ≤ a) (hh : a ≤ 2*k) (he : |log b-log a| ≤ U) :
    |frequency U * (b-a)/k| ≤ 1 ∧
      frequency U / (2*U) * |log b-log a| ≤ |frequency U * (b-a)/k| := by
  have hu' : 0 < U := by linarith only [hu]
  have hf := frequency_pos U
  rw [abs_div,abs_mul,abs_of_pos hf,abs_of_pos hk]
  constructor
  · have ht := Real.exp_le_exp.mpr ((le_abs_self _).trans he)
    rw [Real.exp_sub,Real.exp_log ha,Real.exp_log hb,div_le_iff₀ ha] at ht
    have hv := Real.one_le_exp hu'.le
    have hg : |b-a| ≤ exp U * (2*k) := by
      exact abs_le.mpr ⟨by linarith only [hb,hh,mul_le_mul_of_nonneg_right hv hk.le],
        by linarith only [ht,ha,mul_le_mul_of_nonneg_left hh (Real.exp_pos U).le]⟩
    rw [frequency,Real.exp_neg]
    field_simp
    linarith only [hg,mul_pos hk (Real.exp_pos U)]
  have hg := Gaussian.active_margin hk hl hb
  rw [abs_sub_comm (log a)] at hg
  have hx := ((div_le_div_of_nonneg_right (clipped_lower hu (abs_nonneg _) he)
    (by norm_num : (0:ℝ) ≤ 2)).trans hg).trans (min_le_right _ _)
  apply le_trans _ (le_of_eq (mul_div_assoc (frequency U) |b-a| k).symm)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hx hf.le)

end LastIterate.Lower.Construction
