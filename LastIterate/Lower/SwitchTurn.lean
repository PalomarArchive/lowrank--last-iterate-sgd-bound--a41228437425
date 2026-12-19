module

public import LastIterate.Lower.DyadicTurn

/-!
# Rotation error while the clock switches on
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

variable {n t s : ℕ} {p : Params}

noncomputable def arcSpan (n t s : ℕ) := 16 * r n (t+1) * clipped n t s

theorem Mature.switch_time (h : Mature p n) (ht : t < n) (he : switchDiff n t ≠ 0) :
    (M n:ℝ) ≤ r n (t+1) := by
  rw [← Real.log_le_log_iff (zero_lt_one.trans h.M_large)
    (zero_lt_one.trans_le (r_ge h.pos ht))]
  linarith only [h.switch_far ht he,h.wide]

theorem Mature.switch_radius (h : Mature p n) (hp : Allowed p) (w : Window n t s)
    (he : switchDiff n t ≠ 0) (i : Fin (count n)) :
    |radiusFactor p n (t+1) i - radiusFactor p n (s+1) i| ≤ clipped n t s := by
  have hh := h.switch_far w.ht he
  rcases le_total (distance n t s) 1 with hd | hd
  · rw [h.distance_log w] at hd
    have ht := h.arg_high w.ht (by linarith only [hh,h.wide]) i
    have hs := h.arg_high w.hs (by linarith only [hh,h.wide,abs_le.mp hd]) i
    unfold arg at ht hs
    rw [radiusFactor,radiusFactor,radial_one p ht,radial_one p hs,mul_one,mul_one,abs_sub_comm]
    exact h.chi_distance t s
  have hr {u : ℕ} (hu : u < n) : radiusFactor p n (u+1) i ∈ Set.Icc (0:ℝ) 1 := by
    have hv := (radial_bounds hp.toValid (arg_pos hu i).le).1
    exact ⟨mul_nonneg (clip_range _).1 ((by norm_num : (0:ℝ) ≤ 1/2).trans hv),
      (le_abs_self _).trans (h.radius_abs hp hu i)⟩
  rw [clipped,min_eq_left hd]
  exact abs_le.mpr ⟨by linarith only [(hr w.ht).1,(hr w.hs).2],
    by linarith only [(hr w.ht).2,(hr w.hs).1]⟩

theorem Mature.switch_angle (h : Mature p n) (hp : Allowed p) (w : Window n t s)
    (he : switchDiff n t ≠ 0) (i : Fin (count n)) :
    |cos (swing p n t s i)-1| ≤ 2 ∧
      |cos (swing p n t s i)-1| ≤ 2 * (arcSpan n t s / freqScale n i)^2 := by
  have hu : |cos (swing p n t s i)-1| ≤ 2 :=
    (abs_sub _ _).trans (by rw [abs_one]; linarith only [Real.abs_cos_le_one (swing p n t s i)])
  refine ⟨hu,?_⟩
  have hk := freq_pos i
  have ha := zero_lt_one.trans_le (r_ge h.pos w.ht)
  have hb := zero_lt_one.trans_le (r_ge h.pos w.hs)
  rw [arcSpan,clipped]
  rcases le_total 1 (distance n t s) with hd | hd
  · rw [min_eq_left hd,mul_one]
    have hv := (freq_le h.padding i).trans (h.switch_time w.ht he)
    have hh : 1 ≤ 16 * r n (t+1) / freqScale n i :=
      (one_le_div hk).mpr (by linarith only [hv,ha])
    linarith only [hu,one_le_pow₀ (n := 2) hh]
  rw [min_eq_right hd,h.distance_log w]
  rw [h.distance_log w] at hd
  have hh : |swing p n t s i| ≤
      16*r n (t+1)*|log (r n (s+1))-log (r n (t+1))| / freqScale n i := by
    rw [swing_eq,abs_div,abs_of_pos hk,abs_mul,abs_of_nonneg hp.omega]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hp.frequency).trans
      (short_length ha hb hd)) hk.le
  have hv := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hv
  linarith only [hv,cos_quadratic (swing p n t s i),sq_nonneg (swing p n t s i)]

theorem Mature.switch_cost (h : Mature p n) (hp : Allowed p) (w : Window n t s)
    (he : switchDiff n t ≠ 0) (i : Fin (count n)) :
    switchCost p n t s i ≤ |switchDiff n t| * (freqScale n i * clipped n t s +
      freqScale n i * |cos (swing p n t s i) - 1|) := by
  have hh := h.switch_radius hp w he i
  have hg := h.radius_abs hp w.hs i
  have hv : |radiusFactor p n (s+1) i * (cos (swing p n t s i)-1)| ≤
      |cos (swing p n t s i)-1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hg
  rw [switchCost,mul_comm (freqScale n i) |switchDiff n t|,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (freq_pos i).le
  exact abs_le.mpr ⟨by linarith only [abs_le.mp hh,abs_le.mp hv],
    by linarith only [abs_le.mp hh,abs_le.mp hv]⟩

end LastIterate.Lower.Construction
