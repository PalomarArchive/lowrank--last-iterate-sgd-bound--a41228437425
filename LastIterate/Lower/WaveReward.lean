module

public import LastIterate.Lower.ActiveScale

/-!
# Positive angular gain and the cost at the clipped boundary
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params} {U : ℝ}

noncomputable def swing (p : Params) (n t s : ℕ) (i : Fin (count n)) :=
  angle p n (s+1) i - angle p n (t+1) i

theorem swing_eq (p : Params) (n t s : ℕ) (i : Fin (count n)) :
    swing p n t s i = p.ω * (r n (s+1)-r n (t+1)) / freqScale n i := by
  rw [swing,angle,angle,← sub_div,← mul_sub]

noncomputable def reward (p : Params) (n t s : ℕ) (i : Fin (count n)) :=
  scaleWeight n i * bump (arg n t i) * radial p (arg n s i) * (1-cos (swing p n t s i))

noncomputable def rewards (p : Params) (n t s : ℕ) := ∑ i, reward p n t s i

theorem Mature.reward_nonneg (h : Mature p n) (hp : Allowed p) (hs : s < n)
    (t : ℕ) (i : Fin (count n)) : 0 ≤ reward p n t s i := by
  have hh := (radial_bounds hp.toValid (arg_pos hs i).le).1
  exact mul_nonneg (mul_nonneg (mul_nonneg (h.weight_i i).1.le (bump_nonneg _))
    (by linarith only [hh])) (sub_nonneg.mpr (Real.cos_le_one _))

theorem Mature.rewards_near (h : Mature p n) (hp : Allowed p) (w : Window n t s)
    (hu : 4 ≤ U) (ho : p.ω = frequency U) (hd : lateDistance n t s ≤ U)
    (ha : 0 < y n (t+1)) (hb : 0 < y n (s+1)) :
    gainCoeff U * sourceWeight n t * lateDistance n t s ^ 2 ≤ rewards p n t s := by
  obtain ⟨i,hl,hh⟩ := h.active_scale w.ht (h.y_active w.ht ha).le
  have hk := freq_pos i
  have he := (h.lateDistance_eq w.ht w.hs ha hb).trans (h.distance_log w)
  rw [he] at hd
  obtain ⟨h1,h2⟩ := swing_range hu (hk.trans_le hl)
    (zero_lt_one.trans_le (r_ge h.pos w.hs)) hk hl hh hd
  rw [← he] at h2
  rw [← ho,← swing_eq] at h1 h2
  rw [ho] at h2
  have hu' : 0 < U := by linarith only [hu]
  have hf := frequency_pos U
  have hr := (radial_bounds hp.toValid (arg_pos w.hs i).le).1
  have hv := Wave.radial_gain (h.weight_i i).1.le zero_le_one hr h1
    (by unfold lateDistance; positivity) h2
  apply le_trans _ (single_le_sum (f := reward p n t s)
    (fun j _ ↦ h.reward_nonneg hp w.hs t j) (mem_univ i))
  rw [reward,bump_active (x := arg n t i) ((one_le_div hk).mpr hl) ((div_le_iff₀ hk).mpr hh)]
  apply le_trans _ hv
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.scale_dominates i hl)
    (show 0 ≤ gainCoeff U by exact (gainCoeff_pos hu).le)) (sq_nonneg _)).trans
  unfold gainCoeff
  exact le_of_eq (by ring)

theorem Mature.edge_weight (h : Mature p n) (hu : 4 ≤ U) (hd : lateDistance n t s ≤ U)
    (he : ¬ (0 < y n (t+1) ∧ 0 < y n (s+1))) :
    sourceWeight n t ≤ exp (U/8) / L n := by
  have h0 : 0 ≤ U := by linarith only [hu]
  have ht : y n (t+1) ≤ U := by
    by_cases ha : 0 < y n (t+1)
    · have hh := le_of_not_gt (fun hb ↦ he ⟨ha,hb⟩)
      unfold lateDistance at hd
      linarith only [abs_le.mp hd,hh]
    exact (le_of_not_gt ha).trans h0
  have hh := weight_ratio h.horizon (y_nonneg n (t+1))
  rw [weight_zero,sub_zero] at hh
  have hl := zero_lt_one.trans_le (log_ge h.horizon)
  exact hh.trans ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 8))) (by positivity)).trans
      (le_of_eq (by ring)))

end LastIterate.Lower.Construction
