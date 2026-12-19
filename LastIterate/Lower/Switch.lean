module

public import LastIterate.Lower.TurnError

/-!
# Location and speed of the amplitude switch
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {p : Params} {n t s : ℕ}

noncomputable def clipped (n t s : ℕ) := min 1 (distance n t s)
noncomputable def switchDiff (n t : ℕ) := χ n t - χ n (t+1)

theorem clipped_nonneg (n t s : ℕ) : 0 ≤ clipped n t s :=
  le_min zero_le_one (distance_nonneg _ _ _)

theorem Mature.chi_distance (h : Mature p n) (t s : ℕ) :
    |χ n (s+1)-χ n (t+1)| ≤ clipped n t s := by
  have ha : χ n (t+1) ∈ Set.Icc (0:ℝ) 1 := clip_range _
  have hb : χ n (s+1) ∈ Set.Icc (0:ℝ) 1 := clip_range _
  apply le_min (abs_le.mpr ⟨by linarith only [ha.2,hb.1],by linarith only [ha.1,hb.2]⟩)
  unfold χ
  apply (clip_lip _ _).trans
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (zero_lt_one.trans_le h.stretch)]
  exact div_le_self (abs_nonneg _) h.stretch

theorem Mature.chi_speed (h : Mature p n) (ht : t < n) :
    |switchDiff n t| ≤ 1000 / (L n * r n (t+1)) := by
  have hm := M₀_pos h.pos h.many
  have ha := zero_lt_one.trans_le (r_ge h.pos ht)
  have hb := zero_lt_one.trans_le (r_ge h.pos ht.le)
  have hh := zero_lt_one.trans_le h.stretch
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  have he : r n (t+1) ≤ r n t := time_antitone _ (Nat.le_succ _)
  unfold switchDiff χ
  apply (clip_lip _ _).trans
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hh]
  apply (div_le_div_of_nonneg_right (abs_max_sub_max_le_abs _ _ _) hh.le).trans
  rw [Real.log_div (by positivity) hb.ne', Real.log_div (by positivity) ha.ne',
    sub_sub_sub_cancel_left, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha he)),
    div_le_div_iff₀ hh (by positivity)]
  have hg := log_step ha he (r_step n t).le
  linarith only [mul_le_mul_of_nonneg_left hg hl.le,log_upper h.pos h.many]

theorem Mature.chi_on (h : Mature p n) (ht : t ≤ n)
    (he : log (r n t) - log (M n) ≤ B n + 10) : χ n t = 1 := by
  have hm := M₀_pos h.pos h.many
  have hr := zero_lt_one.trans_le (r_ge h.pos ht)
  have hh : log (M₀ n) - log (r n t) ≤ ξ n t := by
    rw [← Real.log_div (by positivity) hr.ne']
    exact le_max_left _ _
  rw [χ,clip]
  apply min_eq_left
  apply le_max_of_le_right
  rw [le_div_iff₀ (zero_lt_one.trans_le h.stretch)]
  linarith only [hh,he,h.M_depth.1,mul_le_mul_of_nonneg_right h.big (B_pos h.many).le,h.wide]

theorem Mature.switch_far (h : Mature p n) (ht : t < n) (he : switchDiff n t ≠ 0) :
    B n + 9 < log (r n (t+1)) - log (M n) := by
  by_contra! hh
  have ha := log_shift (r_ge h.pos ht)
  rw [← r_step n t] at ha
  exact he (sub_eq_zero.mpr ((h.chi_on ht.le (by linarith only [ha,hh])).trans
    (h.chi_on ht (by linarith only [hh])).symm))

theorem Mature.arg_high (h : Mature p n) (ht : t < n)
    (he : 2 ≤ log (r n (t+1)) - log (M n)) (i : Fin (count n)) : 3 ≤ arg n t i := by
  have hm := zero_lt_one.trans h.M_large
  have hr := zero_lt_one.trans_le (r_ge h.pos ht)
  apply (le_div_iff₀ (freq_pos i)).mpr
  apply (mul_le_mul_of_nonneg_left (freq_le h.padding i) (by norm_num : (0:ℝ) ≤ 3)).trans
  rw [← Real.log_le_log_iff (by positivity) hr,Real.log_mul (by norm_num) hm.ne']
  linarith only [he,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem Mature.bump_on (h : Mature p n) (w : Window n t s) (i : Fin (count n))
    (he : bump (arg n t i) ≠ 0) :
    χ n (t+1) = 1 ∧ χ n t = 1 ∧ χ n (s+1) = 1 := by
  have hu := lt_of_not_ge (fun hh ↦ he (bump_off_high (h.arg_high w.ht hh i)))
  have ha := log_shift (r_ge h.pos w.ht)
  rw [← r_step n t] at ha
  exact ⟨h.chi_on w.ht (by linarith only [hu,h.wide]),
    h.chi_on w.ht.le (by linarith only [hu,ha,h.wide]),
    h.chi_on w.hs (by linarith only [hu,w.gap])⟩

end LastIterate.Lower.Construction
