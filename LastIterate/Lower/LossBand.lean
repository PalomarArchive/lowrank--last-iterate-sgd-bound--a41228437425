module

public import LastIterate.Lower.DyadicMass

/-!
# Dyadic support and size of the radial losses
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params} {a b k : ℝ}

noncomputable def arg (n t : ℕ) (i : Fin (count n)) := r n (t+1) / freqScale n i

noncomputable def charge (n t s : ℕ) (i : Fin (count n)) :=
  scaleWeight n i * loss (arg n t i) (arg n s i)

noncomputable def charges (n t s : ℕ) := ∑ i, charge n t s i

theorem arg_pos (ht : t < n) (i : Fin (count n)) : 0 < arg n t i :=
  div_pos (zero_lt_one.trans_le (r_ge (by omega) ht)) (freq_pos i)

theorem Mature.weight_i (h : Mature p n) (i : Fin (count n)) :
    0 < scaleWeight n i ∧ scaleWeight n i ≤ 1 := weight_bounds h.horizon _

theorem Mature.scale_ge (h : Mature p n) (ht : t < n) (i : Fin (count n))
    (ha : 1/2 ≤ arg n t i) : y n (t+1) - 1 ≤ logScale n i := by
  have hk := freq_pos i
  have hm := zero_lt_one.trans h.M_large
  have hr := zero_lt_one.trans_le (r_ge h.pos ht)
  have hu : freqScale n i ≤ 2 * r n (t+1) := by
    linarith only [(le_div_iff₀ hk).mp ha]
  have hh := Real.log_le_log hk hu
  rw [Real.log_mul (by norm_num) hr.ne'] at hh
  rw [logScale,y, Real.log_div hm.ne' hk.ne', Real.log_div hm.ne' hr.ne',sub_le_iff_le_add]
  exact max_le (by linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    (by linarith only [Real.log_le_log hk (freq_le h.padding i)])

theorem Mature.scale_le (h : Mature p n) (ht : t < n) (i : Fin (count n))
    (ha : arg n t i ≤ 3) : logScale n i ≤ y n (t+1) + 2 := by
  have hk := freq_pos i
  have hm := zero_lt_one.trans h.M_large
  have hr := zero_lt_one.trans_le (r_ge h.pos ht)
  have hh := Real.log_le_log hr ((div_le_iff₀ hk).mp ha)
  rw [Real.log_mul (by norm_num) hk.ne'] at hh
  rw [logScale,y,Real.log_div hm.ne' hk.ne',Real.log_div hm.ne' hr.ne']
  linarith only [le_max_left (log (M n) - log (r n (t+1))) 0,hh,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem Mature.loss_band (h : Mature p n) (w : Window n t s) (i : Fin (count n))
    (hi : 0 < charge n t s i) :
    y n (t+1) - 1 ≤ logScale n i ∧ logScale n i ≤ max (y n (t+1)) (y n (s+1)) + 2 := by
  obtain ⟨ha,hb⟩ := loss_support (pos_of_mul_pos_right hi (h.weight_i i).1.le)
  refine ⟨h.scale_ge w.ht i ha,?_⟩
  rcases min_le_iff.mp hb with he | he
  · exact (h.scale_le w.ht i he).trans (add_le_add_left (le_max_left _ _) _)
  exact (h.scale_le w.hs i he).trans (add_le_add_left (le_max_right _ _) _)

theorem loss_distance (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    loss (a/k) (b/k) ≤ 5000 * (min 1 |log b-log a|)^2 := by
  have hu := loss_bound (div_pos ha hk).le (div_pos hb hk).le
  rcases le_total 1 |log b-log a| with hd | hd
  · rw [min_eq_left hd]
    linarith only [hu]
  rw [min_eq_right hd]
  rcases le_or_gt (loss (a/k) (b/k)) 0 with he | he
  · exact he.trans (by positivity)
  have hh : |b-a| ≤ 48*k*|log b-log a| := by
    rcases min_le_iff.mp (loss_support he).2 with hx | hx
    · apply (short_length ha hb hd).trans
      exact mul_le_mul_of_nonneg_right (by linarith only [(div_le_iff₀ hk).mp hx]) (abs_nonneg _)
    rw [abs_sub_comm,abs_sub_comm (log b)]
    rw [abs_sub_comm] at hd
    apply (short_length hb ha hd).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [(div_le_iff₀ hk).mp hx]) (abs_nonneg _)
  have hv : |b/k-a/k| ≤ 48 * |log b-log a| := by
    rw [← sub_div,abs_div,abs_of_pos hk,div_le_iff₀ hk]
    linarith only [hh]
  linarith only [loss_quad (a/k) (b/k),pow_le_pow_left₀ (abs_nonneg _) hv 2,
    sq_nonneg |log b-log a|]

theorem Mature.distance_log (h : Mature p n) (w : Window n t s) :
    distance n t s = |log (r n (s+1))-log (r n (t+1))| := by
  rw [distance,h.ramp_progress w.ht w.hs w.hc w.hd,abs_sub_comm]

end LastIterate.Lower.Construction
