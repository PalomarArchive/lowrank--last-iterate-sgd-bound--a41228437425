module

public import LastIterate.Lower.WaveGap

/-!
# Location of the late window with integer cutoffs
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params}

theorem Mature.M_pos (h : Mature p n) : 0 < M n := by
  have hm : 0 < stages n := by have := h.many; omega
  apply Nat.div_pos _ (by positivity)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < stages n^(100*stages n))).mpr
  rw [← pow_add]
  exact (Nat.pow_le_pow_right hm (by omega : 700*stages n + 100*stages n ≤ 10000*stages n)).trans
    ((stages_lower h.pos).trans (Nat.le_add_right n (pad n)))

theorem Mature.M_depth (h : Mature p n) :
    7 * stages n * B n ≤ log (M₀ n) - log (M n) ∧
    log (M₀ n) - log (M n) ≤ 7 * stages n * B n + 1 := by
  have hm : 0 < stages n := by have := h.many; omega
  have hM := h.M_pos
  have hM' := M₀_pos h.pos h.many
  have ha : (stages n:ℝ)^(700*stages n) * M n ≤ M₀ n := by
    exact_mod_cast Nat.mul_div_le (M₀ n) (stages n^(700*stages n))
  have hb : (M₀ n:ℝ) ≤ (stages n:ℝ)^(700*stages n) * (2 * M n) := by
    have hh : M₀ n < stages n^(700*stages n) * (M n + 1) :=
      Nat.lt_mul_div_succ _ (by positivity)
    exact_mod_cast hh.le.trans (Nat.mul_le_mul_left _ (show M n + 1 ≤ 2 * M n by omega))
  have hx := Real.log_le_log (by positivity) ha
  have hy := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hx hy
  rw [Real.log_mul (by norm_num) (by positivity)] at hy
  push_cast at hx hy
  unfold B width
  constructor
  · linarith only [hx]
  linarith only [hy,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem Mature.y_eq (h : Mature p n) (ht : t ≤ n) :
    y n t = max (ξ n t - (log (M₀ n) - log (M n))) 0 := by
  have hr := zero_lt_one.trans_le (r_ge h.pos ht)
  have hM := h.M_pos
  have hM' := M₀_pos h.pos h.many
  rw [y,ξ,Real.log_div (by positivity) hr.ne',Real.log_div (by positivity) hr.ne',
    ← max_sub_sub_right]
  have he : 0 - (log (M₀ n) - log (M n)) ≤ 0 := by
    linarith only [h.M_depth.1,h.stretch]
  rw [max_assoc,max_eq_right he]
  ring_nf

theorem Mature.pre_clock (h : Mature p n) (ht : t ≤ n) (he : ξ n t ≤ 5 * stages n * B n) :
    χ n t = 0 ∧ 3 * (M n:ℝ) ≤ r n t ∧ y n t = 0 := by
  have hr := zero_lt_one.trans_le (r_ge h.pos ht)
  have hM := h.M_pos
  have hM' := M₀_pos h.pos h.many
  have hh : log (M₀ n) - log (r n t) ≤ 5 * stages n * B n := by
    rw [← Real.log_div (by positivity) hr.ne']
    exact (le_max_left _ _).trans he
  refine ⟨?_,?_,?_⟩
  · rw [χ,clip,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
      (zero_le_one.trans h.stretch)),min_eq_right zero_le_one]
  · apply (Real.log_le_log_iff (by positivity) hr).mp
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [hh, h.M_depth.1,h.stretch,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  rw [h.y_eq ht,max_eq_right (by linarith only [he,h.M_depth.1,h.stretch] :
    ξ n t - (log (M₀ n) - log (M n)) ≤ 0)]

def switched (n t s : ℕ) :=
  5 * stages n * B n < max (ξ n (t+1)) (ξ n (s+1))

theorem Mature.fast_zero (h : Mature p n) (he : ¬ switched n t s) : fastBudget n t s = 0 := by
  have hx : ¬ reached n t s := by
    unfold reached
    unfold switched at he
    linarith only [le_of_not_gt he,h.stretch]
  exact ite_eq_right hx

theorem Mature.before_switch (h : Mature p n) (ht : t < n) (hs : s < n)
    (he : ¬ switched n t s) : lateGain p n t s = 0 := by
  obtain ⟨hx,hy⟩ := max_le_iff.mp (le_of_not_gt he)
  obtain ⟨h1,h2,h3⟩ := h.pre_clock ht hx
  obtain ⟨h4,h5,h6⟩ := h.pre_clock hs hy
  have hM := Nat.cast_nonneg (α := ℝ) (M n)
  have hu : (M n:ℝ) ≤ r n (t+1) := by linarith only [hM,h2]
  have hv : (M n:ℝ) ≤ r n (s+1) := by linarith only [hM,h5]
  have hd : driftGain p n t s = 0 := by simp [driftGain,h3,h6,ratio_zero]
  have hc : smoothGain p n t s = 0 := by
    simp [smoothGain,clockHeight,cross,min_eq_right hu,min_eq_right hv]
  have hw (i : Fin (count n)) : waveGain p n t s i = 0 := by
    have ha : 3 ≤ r n (t+1) / freqScale n i :=
      (le_div_iff₀ (freq_pos i)).mpr (by linarith only [h2, freq_le h.padding i])
    have hb : 3 ≤ r n (s+1) / freqScale n i :=
      (le_div_iff₀ (freq_pos i)).mpr (by linarith only [h5, freq_le h.padding i])
    have hi := intervalIntegral.integral_add_adjacent_intervals
      ((bump_continuous.pow 2).intervalIntegrable (r n (t+1) / freqScale n i)
        (r n (s+1) / freqScale n i) (μ := MeasureTheory.volume))
      ((bump_continuous.pow 2).intervalIntegrable _ 3)
    simp only [Pi.pow_apply,bump_sq_zero ha,bump_sq_zero hb,add_zero] at hi
    simp [waveGain,hi,turnAt,turn,radiusFactor,h1,h4]
  simp [lateGain,hd,hc,hw]

end LastIterate.Lower.Construction
