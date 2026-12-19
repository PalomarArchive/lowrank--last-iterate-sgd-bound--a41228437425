module

public import LastIterate.Lower.Velocity

/-!
# The integer grid of clipped clock times
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params}

noncomputable def clockTime (n t : ℕ) := min (r n t) (M n)

theorem clockTime_le (n t : ℕ) : clockTime n t ≤ M n := min_le_right _ _

theorem Mature.M_pad (h : Mature p n) : pad n < M n := by
  by_contra! hh
  have hu : y n n = 0 := by
    rw [y,terminal_time]
    exact max_eq_right (Real.log_nonpos (by positivity)
      ((div_le_one (by exact_mod_cast pad_pos h.pos : (0:ℝ) < pad n)).mpr (by exact_mod_cast hh)))
  have hv : ξ n n - (log (M₀ n) - log (M n)) ≤ 0 := by
    rw [h.y_eq le_rfl] at hu
    exact (le_max_left _ _).trans hu.le
  linarith only [hv,h.M_depth.2,h.stretch,terminal_ξ h.pos h.many]

theorem Mature.M_large (h : Mature p n) : (1:ℝ) < M n := by
  exact_mod_cast h.padding.trans h.M_pad

theorem Mature.clock_gt (h : Mature p n) (ht : t ≤ n) : 1 < clockTime n t :=
  lt_min (lt_of_lt_of_le (by exact_mod_cast h.padding : (1:ℝ) < pad n) (pad_le_time ht)) h.M_large

theorem Mature.clock_log (h : Mature p n) (ht : t ≤ n) :
    log (clockTime n t) = log (M n) - y n t := by
  have hr := zero_lt_one.trans_le (r_ge h.pos ht)
  have hm := zero_lt_one.trans h.M_large
  rw [clockTime,y,Real.log_div hm.ne' hr.ne']
  rcases le_total (r n t) (M n) with he | he
  · rw [min_eq_left he,max_eq_left (sub_nonneg.mpr (Real.log_le_log hr he)),sub_sub_cancel]
  rw [min_eq_right he,max_eq_right (sub_nonpos.mpr (Real.log_le_log hm he)),sub_zero]

theorem Mature.clock_diff (h : Mature p n) (ht : t ≤ n) (hs : s ≤ n) :
    log (clockTime n t) - log (clockTime n s) = y n s - y n t := by
  rw [h.clock_log ht,h.clock_log hs,sub_sub_sub_cancel_left]

theorem Mature.clock_weight (h : Mature p n) (ht : t ≤ n) :
    W n (clockTime n t) = weight n (y n t) := by
  rw [W,Real.log_div (zero_lt_one.trans h.M_large).ne' (zero_lt_one.trans (h.clock_gt ht)).ne',
    h.clock_log ht,sub_sub_cancel]

theorem clock_grid (n t : ℕ) : ∃ i : ℤ, clockTime n t = (i:ℝ) := by
  refine ⟨min ((N n:ℤ) - t) (M n),?_⟩
  simp [clockTime,r]

theorem clock_spacing (he : clockTime n t < clockTime n s) :
    clockTime n t + 1 ≤ clockTime n s := by
  obtain ⟨i,hi⟩ := clock_grid n t
  obtain ⟨j,hj⟩ := clock_grid n s
  rw [hi,hj] at he ⊢
  have hh : i < j := by exact_mod_cast he
  exact_mod_cast (show i+1 ≤ j by omega)

theorem clock_next (he : clockTime n (t+1) < M n) :
    clockTime n t = clockTime n (t+1) + 1 := by
  have hu : clockTime n (t+1) < clockTime n t := by
    apply lt_min _ he
    rw [r_step n t]
    exact (min_le_left _ _).trans_lt (lt_add_one _)
  exact le_antisymm (min_time n t (M n)).2 (clock_spacing hu)

noncomputable def smoothProduct (p : Params) (n : ℕ) (a b c : ℝ) :=
  pairing (fun j ↦ latePath p n c j - latePath p n a j)
    (fun j ↦ latePath p n b j - latePath p n a j)

theorem Mature.smooth_integral (h : Mature p n) (hp : Allowed p) (ht : t < n) (hs : s < n) :
    smoothGain p n t s =
    (∫ x in clockTime n (t+1)..clockTime n (s+1), energy p n x) -
      smoothProduct p n (clockTime n (t+1)) (clockTime n (s+1)) (clockTime n t) := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (h.energy_int hp (h.clock_gt ht) (h.clock_gt hs))
    (h.energy_int hp (h.clock_gt hs) h.M_large)
  apply congrArg (· - smoothProduct p n (clockTime n (t+1)) (clockTime n (s+1)) (clockTime n t))
    (show -(∫ x in clockTime n (s+1)..(M n:ℝ), energy p n x) -
      -(∫ x in clockTime n (t+1)..(M n:ℝ), energy p n x) =
      (∫ x in clockTime n (t+1)..clockTime n (s+1), energy p n x) from by
        linarith only [he])

end LastIterate.Lower.Construction
