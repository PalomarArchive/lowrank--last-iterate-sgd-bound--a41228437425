module

public import LastIterate.Lower.MainInterpolation

/-!
# Localization of ramps separated by plateaus
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset

variable {m i n t s : ℕ} {x y : ℝ} {p : Params}

noncomputable def stair (m : ℕ) (x : ℝ) :=
  ∑ j ∈ range m, clip (x - 2*j)

theorem clip_mono : Monotone clip := by
  intro x y h
  exact min_le_min_left _ (max_le_max_left _ h)

theorem stair_mono (m : ℕ) : Monotone (stair m) :=
  fun _ _ h ↦ sum_le_sum fun _ _ ↦ clip_mono (sub_le_sub h le_rfl)

theorem stair_range (m : ℕ) (x : ℝ) : stair m x ∈ Set.Icc (0:ℝ) m := by
  refine ⟨sum_nonneg fun _ _ ↦ (clip_range _).1, ?_⟩
  apply (sum_le_sum fun _ _ ↦ (clip_range _).2).trans
  simp

theorem stair_full (m : ℕ) (hx : 2*m-1 ≤ x) : stair m x = m := by
  have he (j : ℕ) (hj : j ∈ range m) : clip (x-2*j) = 1 := by
    have hv : (j:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hj
    exact min_eq_left (le_trans (by linarith only [hx,hv]) (le_max_right _ _))
  simp [stair, sum_congr rfl he]

theorem stair_lower (hi : i ≤ m) (hx : 2*i-1 ≤ x) : (i:ℝ) ≤ stair m x := by
  rw [← stair_full _ hx]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun _ _ _ ↦ (clip_range _).1

theorem stair_stop (hi : i ≤ m) (hx : x ≤ 2*i) : stair m x = stair i x := by
  unfold stair
  rw [← sum_range_add_sum_Ico _ hi, sum_eq_zero (s := Ico i m), add_zero]
  intro k hk
  have hh : (i:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
  rw [clip, max_eq_left (by linarith only [hx,hh] : x-2*k ≤ 0), min_eq_right zero_le_one]

theorem stair_upper (hi : i ≤ m) (hx : x ≤ 2*i) : stair m x ≤ i := by
  rw [stair_stop hi hx]
  exact (stair_range _ _).2

theorem stair_ramp (hi : i < m) (hl : 2*i-1 ≤ x) (hu : x ≤ 2*i+2) :
    stair m x = i + clip (x-2*i) := by
  rw [stair_stop (Nat.succ_le_of_lt hi) (by push_cast; linarith only [hu])]
  exact (sum_range_succ _ _).trans (congrArg (· + clip (x-2*i)) (stair_full i hl))

/-- An interval of normalized length below one cannot include parts of two ramps. -/
theorem stair_short (m : ℕ) (hxy : x ≤ y) (hd : y-x < 1) :
    (⌊stair m x⌋₊:ℝ) ≤ stair m y ∧ stair m y ≤ ⌊stair m x⌋₊+1 ∧
      stair m y - stair m x ≤ y - x := by
  let k := ⌊stair m x⌋₊
  have hv := stair_mono m hxy
  have hk : (k:ℝ) ≤ stair m x := Nat.floor_le (stair_range m x).1
  have hk' : stair m x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : k ≤ m := by exact_mod_cast hk.trans (stair_range _ _).2
  refine ⟨hk.trans hv, ?_⟩
  change stair m y ≤ (k:ℝ)+1 ∧ _
  rcases hm.eq_or_lt with he | he
  · have h1 := (stair_range m y).2
    have h2 : (k:ℝ) = m := by exact_mod_cast he
    constructor <;> linarith only [hk,h1,h2,hxy]
  have hx : x < 2*k+1 := by
    by_contra! h
    have h1 := stair_lower he (by push_cast; linarith only [h] : 2*((k+1:ℕ):ℝ)-1 ≤ x)
    push_cast at h1
    exact hk'.not_ge h1
  have hy : y ≤ 2*k+2 := by linarith only [hx,hd]
  refine ⟨by exact_mod_cast (stair_upper he (by push_cast; linarith only [hy] :
    y ≤ 2*((k+1:ℕ):ℝ))), ?_⟩
  rcases le_or_gt y (2*k) with h | h
  · linarith only [hk,hxy,stair_upper hm h]
  have hu : 2*k-1 ≤ x := by linarith only [h,hd]
  have hl := clip_lip (y-2*k) (x-2*k)
  rw [sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr hxy)] at hl
  rw [stair_ramp he hu (hxy.trans hy), stair_ramp he (hu.trans hxy) hy,
    add_sub_add_left_eq_sub]
  exact (abs_le.mp hl).2

noncomputable def phase (n t : ℕ) := (ξ n t - stages n * B n / 2) / B n

theorem z_eq (hm : 2 ≤ stages n) (t : ℕ) :
    z n t = stair (5*stages n) (phase n t) := by
  have hb := B_pos hm
  unfold z stair phase
  apply sum_congr rfl
  intro i _
  rw [sub_div, mul_div_cancel_right₀ _ hb.ne']

theorem phase_sub (n t s : ℕ) :
    phase n s - phase n t = (ξ n s - ξ n t) / B n := by
  rw [phase, phase, ← sub_div, sub_sub_sub_cancel_right]

theorem Mature.ramp_progress (h : Mature p n) (ht : t < n) (hs : s < n)
    (hc : cutoff n ≤ t) (hd : cutoff n ≤ s) :
    ξ n (s+1) - ξ n (t+1) = log (r n (t+1)) - log (r n (s+1)) := by
  have he {j : ℕ} (hj : j < n) (hcj : cutoff n ≤ j) :
      ξ n (j+1) = log (M₀ n) - log (r n (j+1)) := by
    have hr := zero_lt_one.trans_le (r_ge h.pos hj)
    have hm := M₀_pos h.pos h.many
    rw [ξ, max_eq_left (Real.log_nonneg ((one_le_div hr).mpr (h.after hcj))),
      Real.log_div (by positivity) hr.ne']
  rw [he hs hd, he ht hc, sub_sub_sub_cancel_left]

end LastIterate.Lower.Construction
